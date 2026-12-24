-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineSupply.Types
import Rust.LargeEngineSupply.Funs.Supply
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::places::classes]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.classes_loop0_loop0.body
  (v : alloc.vec.Vec program.Step) (round : Std.Usize) (kind : Std.Usize)
  (ring : base.Ring) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec places.Class) (v1 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    places.Class) × (alloc.vec.Vec Std.Usize) × Std.Usize) ((alloc.vec.Vec
    places.Class) × (alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, v1, i))
  | some i1 =>
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i1
    let this ←
      match step.kind with
      | program.Kind.Gate _ => ok 0#usize
      | program.Kind.Lift _ _ _ _ _ _ => ok 1#usize
      | program.Kind.Values _ _ => ok 2#usize
    if step.round = round
    then
      let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq step.ring ring
      if b
      then
        if this = kind
        then
          if kind = 2#usize
          then
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array
                Std.Usize 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let a := Array.repeat 7#usize 0#u8
            let out1 ←
              alloc.vec.Vec.push out
                ({ kind, ring, steps := ret, lanes := step.count, _fill := a }
                : places.Class)
            ok (cont (iter1, out1, v1, i))
          else
            let v2 ← alloc.vec.Vec.push v1 i1
            let i2 ← i + step.count
            ok (cont (iter1, out, v2, i2))
        else ok (cont (iter1, out, v1, i))
      else ok (cont (iter1, out, v1, i))
    else ok (cont (iter1, out, v1, i))

/-- [large_engine::places::classes]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.classes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (round : Std.Usize) (out : alloc.vec.Vec places.Class) (kind : Std.Usize)
  (ring : base.Ring) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec places.Class) × (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, v2, i1) => places.classes_loop0_loop0.body v round kind
      ring iter1 out1 v2 i1)
    (iter, out, v1, i)

/-- [large_engine::places::classes]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.classes_loop0.body
  (plan : program.Plan) (round : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec places.Class) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    places.Class)) (alloc.vec.Vec places.Class))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s ← lift (Array.to_slice base.RINGS)
    let i := Slice.len s
    let kind ← k / i
    let s1 ← lift (Array.to_slice base.RINGS)
    let i1 := Slice.len s1
    let i2 ← k % i1
    let ring ← Array.index_usize base.RINGS i2
    let a := Array.repeat 7#usize 0#u8
    let i3 := alloc.vec.Vec.len plan.steps
    let (out1, v, i4) ←
      places.classes_loop0_loop0 { start := 0#usize, «end» := i3 } plan.steps
        round out kind ring (alloc.vec.Vec.new Std.Usize) 0#usize
    if i4 > 0#usize
    then
      let out2 ←
        alloc.vec.Vec.push out1
          ({ kind, ring, steps := v, lanes := i4, _fill := a } : places.Class)
      ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [large_engine::places::classes]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.classes_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (round : Std.Usize) (out : alloc.vec.Vec places.Class) :
  Result (alloc.vec.Vec places.Class)
  := do
  loop
    (fun (iter1, out1) => places.classes_loop0.body plan round iter1 out1)
    (iter, out)

/-- [large_engine::places::classes]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.classes
  (plan : program.Plan) (round : Std.Usize) :
  Result (alloc.vec.Vec places.Class)
  := do
  let s ← lift (Array.to_slice base.RINGS)
  let i := Slice.len s
  let i1 ← 3#usize * i
  places.classes_loop0 { start := 0#usize, «end» := i1 } plan round
    (alloc.vec.Vec.new places.Class)

/-- [large_engine::places::drawn]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.drawn_loop.body
  (v : alloc.vec.Vec program.Node) (pool : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (lanes : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, lanes))
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    match n.op with
    | program.Op.Drawn words =>
      if words.pool = pool
      then
        let out1 ← alloc.vec.Vec.push out i
        let n1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i
        let lanes1 ← lanes + n1.count
        ok (cont (iter1, out1, lanes1))
      else ok (cont (iter1, out, lanes))
    | program.Op.Given => ok (cont (iter1, out, lanes))
    | program.Op.Chosen _ => ok (cont (iter1, out, lanes))
    | program.Op.Kept _ => ok (cont (iter1, out, lanes))
    | program.Op.Root _ => ok (cont (iter1, out, lanes))
    | program.Op.Iota _ => ok (cont (iter1, out, lanes))
    | program.Op.Sum _ _ => ok (cont (iter1, out, lanes))
    | program.Op.Parity _ => ok (cont (iter1, out, lanes))
    | program.Op.Cast _ => ok (cont (iter1, out, lanes))
    | program.Op.Part _ _ => ok (cont (iter1, out, lanes))
    | program.Op.Join _ => ok (cont (iter1, out, lanes))
    | program.Op.Pick _ _ => ok (cont (iter1, out, lanes))

/-- [large_engine::places::drawn]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.drawn_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (pool : Std.Usize) (out : alloc.vec.Vec Std.Usize) (lanes : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, lanes1) => places.drawn_loop.body v pool iter1 out1
      lanes1)
    (iter, out, lanes)

/-- [large_engine::places::drawn]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.drawn
  (plan : program.Plan) (pool : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  let i := alloc.vec.Vec.len plan.nodes
  places.drawn_loop { start := 0#usize, «end» := i } plan.nodes pool
    (alloc.vec.Vec.new Std.Usize) 0#usize

/-- [large_engine::places::dealt_by]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.dealt_by_loop.body
  (t : points.Terms) (j : Std.Usize) (count : Std.Usize) (run1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × Std.Usize) ((alloc.vec.Vec (Std.Usize ×
    Std.Usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sum))
  | some k =>
    let i ← k * run1
    let b ← program.deals t run1 i j
    if b
    then
      let i1 ← k * run1
      let i2 ← k * run1
      let i3 ← count - i2
      let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize run1 i3
      let out1 ← alloc.vec.Vec.push out (i1, i4)
      let i5 ← k * run1
      let i6 ← count - i5
      let i7 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize run1 i6
      let sum1 ← sum + i7
      ok (cont (iter1, out1, sum1))
    else ok (cont (iter1, out, sum))

/-- [large_engine::places::dealt_by]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.dealt_by_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms) (j : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (sum : Std.Usize)
  (count : Std.Usize) (run1 : Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, sum1) => places.dealt_by_loop.body t j count run1 iter1
      out1 sum1)
    (iter, out, sum)

/-- [large_engine::places::dealt_by]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.dealt_by
  (plan : program.Plan) (node : Std.Usize) (j : Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes node
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes node
  match n1.op with
  | program.Op.Drawn _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Given => ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Chosen run1 =>
    let i ← core.num.Usize.div_ceil n.count run1
    places.dealt_by_loop { start := 0#usize, «end» := i } plan.terms j
      (alloc.vec.Vec.new (Std.Usize × Std.Usize)) 0#usize n.count run1
  | program.Op.Kept _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Root _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Iota _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Sum _ _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Parity _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Cast _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Part _ _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Join _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)
  | program.Op.Pick _ _ =>
    ok (alloc.vec.Vec.new (Std.Usize × Std.Usize), 0#usize)

/-- [large_engine::places::sent]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.sent
  (plan : program.Plan) (step : program.Step) : Result Std.Usize := do
  match step.kind with
  | program.Kind.Gate _ => points.Terms.values plan.terms step.ring
  | program.Kind.Lift _ _ _ _ _ _ => points.Terms.values plan.terms step.ring
  | program.Kind.Values t _ =>
    match t with
    | program.To.Rows => points.Terms.values plan.terms step.ring
    | program.To.Plain => points.Terms.values plan.terms step.ring
    | program.To.Slots => points.Terms.values plan.terms step.ring
    | program.To.Equal => points.Terms.values plan.terms step.ring
    | program.To.Same _ => ok 1#usize
    | program.To.Load => base.Ring.lanes step.ring
    | program.To.Packed => points.Terms.values plan.terms step.ring
    | program.To.Coordinates _ => points.Terms.values plan.terms step.ring
    | program.To.Level => ok 1#usize

/-- [large_engine::places::held]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.held (step : program.Step) : Result Std.Usize := do
  match step.kind with
  | program.Kind.Gate _ => ok 1#usize
  | program.Kind.Lift _ _ _ _ _ _ => ok 1#usize
  | program.Kind.Values t _ =>
    match t with
    | program.To.Rows => base.Ring.lanes step.ring
    | program.To.Plain => ok 1#usize
    | program.To.Slots => base.Ring.lanes step.ring
    | program.To.Equal => ok 1#usize
    | program.To.Same _ => ok 1#usize
    | program.To.Load => ok 1#usize
    | program.To.Packed => ok 1#usize
    | program.To.Coordinates _ => ok 1#usize
    | program.To.Level => ok 1#usize

/-- [large_engine::places::first]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.first
  («to» : program.To) (lanes : Std.Usize) (count : Std.Usize) (v : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Slots
  if b
  then let i ← v % lanes
       let i1 ← v / lanes
       let i2 ← i1 * count
       ok (i, i2)
  else let i ← v * count
       ok (0#usize, i)

/-- [large_engine::places::to_wires]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.to_wires_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (v : alloc.vec.Vec Clause0_Word) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (wires : base.Planes B Clause0_Word)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some t =>
    let i ← t % 4#usize
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst wires i
    let i1 ← «at» + t
    let i2 ← i1 / 4#usize
    let s1 := alloc.vec.Vec.deref v
    let i3 ← baseBaseInst.get s1 t
    let s2 ← baseBaseInst.put s i2 i3
    let wires1 := plane_mut_back s2
    ok (cont (iter1, wires1))

/-- [large_engine::places::to_wires]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.to_wires_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (wires : base.Planes B Clause0_Word)
  (v : alloc.vec.Vec Clause0_Word) («at» : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, wires1) => places.to_wires_loop0_loop0.body baseBaseInst v
      «at» iter1 wires1)
    (iter, wires)

/-- [large_engine::places::to_wires]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.to_wires_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (values : base.Planes B Clause0_Word) («to» : program.To) (i : Std.Usize)
  (count : Std.Usize) (v : alloc.vec.Vec Clause0_Word) (a : Std.U64)
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : base.Planes B Clause0_Word) (row : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × (base.Planes B Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some v1 =>
    let (plane, «at») ← places.first «to» lanes values.count v1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row.data)
    let t ←
      baseBaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s1 ←
      core.slice.Slice.fill
        baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst s
        t
    let v2 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 ←
      base.Planes.plane baseBaseInst { planes := i, count, data := v } v1
    let s4 ← baseBaseInst.add_scaled s2 s3 a
    let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Rows
    if b
    then
      let v3 := deref_mut_back1 s4
      let wires1 ←
        places.to_wires_loop0_loop0 baseBaseInst
          { start := 0#usize, «end» := values.count } wires v3 «at»
      ok (cont (iter1, wires1, { row with data := v3 }))
    else
      let (s5, plane_mut_back) ← base.Planes.plane_mut baseBaseInst wires plane
      let v3 := deref_mut_back1 s4
      let s6 := alloc.vec.Vec.deref v3
      let s7 ← baseBaseInst.add_lanes s5 «at» s6 0#usize values.count
      let wires1 := plane_mut_back s7
      ok (cont (iter1, wires1, { row with data := v3 }))

/-- [large_engine::places::to_wires]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.to_wires_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (values : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : program.To) (i : Std.Usize) (count : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (wires : base.Planes B Clause0_Word)
  (a : Std.U64) (lanes : Std.Usize) (row : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, wires1, row1) => places.to_wires_loop0.body baseBaseInst
      values «to» i count v a lanes iter1 wires1 row1)
    (iter, wires, row)

/-- [large_engine::places::to_wires]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.to_wires
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : program.To) (values : base.Planes B Clause0_Word)
  (wires : base.Planes B Clause0_Word) (a : Std.U64) :
  Result (base.Planes B Clause0_Word)
  := do
  let r ← baseBaseInst.RING
  let lanes ← base.Ring.lanes r
  let row ← base.Planes.new baseBaseInst 1#usize values.count
  places.to_wires_loop0 baseBaseInst values
    { start := 0#usize, «end» := values.planes } «to» values.planes
    values.count values.data wires a lanes row

/-- [large_engine::places::from_wires]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.from_wires_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (wires : base.Planes B Clause0_Word) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Word)) (alloc.vec.Vec Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some t =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← t % 4#usize
    let s1 ← base.Planes.plane baseBaseInst wires i
    let i1 ← «at» + t
    let i2 ← i1 / 4#usize
    let i3 ← baseBaseInst.get s1 i2
    let s2 ← baseBaseInst.put s t i3
    let v1 := deref_mut_back s2
    ok (cont (iter1, v1))

/-- [large_engine::places::from_wires]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.from_wires_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (wires : base.Planes B Clause0_Word)
  (v : alloc.vec.Vec Clause0_Word) («at» : Std.Usize) :
  Result (alloc.vec.Vec Clause0_Word)
  := do
  loop
    (fun (iter1, v1) => places.from_wires_loop0_loop0.body baseBaseInst wires
      «at» iter1 v1)
    (iter, v)

/-- [large_engine::places::from_wires]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.from_wires_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : program.To) (wires : base.Planes B Clause0_Word) (a : Std.U64)
  (count : Std.Usize) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : base.Planes B Clause0_Word)
  (row : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × (base.Planes B Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some v =>
    let (plane, «at») ← places.first «to» lanes count v
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row.data)
    let t ←
      baseBaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s1 ←
      core.slice.Slice.fill
        baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst s
        t
    let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Rows
    if b
    then
      let v1 := deref_mut_back s1
      let v2 ←
        places.from_wires_loop0_loop0 baseBaseInst
          { start := 0#usize, «end» := count } wires v1 «at»
      let (s2, plane_mut_back) ← base.Planes.plane_mut baseBaseInst values v
      let s3 := alloc.vec.Vec.deref v2
      let s4 ← baseBaseInst.add_scaled s2 s3 a
      let values1 := plane_mut_back s4
      ok (cont (iter1, values1, { row with data := v2 }))
    else
      let v1 := deref_mut_back s1
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s3 ← base.Planes.plane baseBaseInst wires plane
      let s4 ← baseBaseInst.add_lanes s2 0#usize s3 «at» count
      let (s5, plane_mut_back) ← base.Planes.plane_mut baseBaseInst values v
      let v2 := deref_mut_back1 s4
      let s6 := alloc.vec.Vec.deref v2
      let s7 ← baseBaseInst.add_scaled s5 s6 a
      let values1 := plane_mut_back s7
      ok (cont (iter1, values1, { row with data := v2 }))

/-- [large_engine::places::from_wires]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.from_wires_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («to» : program.To)
  (values : base.Planes B Clause0_Word) (wires : base.Planes B Clause0_Word)
  (a : Std.U64) (count : Std.Usize) (lanes : Std.Usize)
  (row : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, values1, row1) => places.from_wires_loop0.body baseBaseInst
      «to» wires a count lanes iter1 values1 row1)
    (iter, values, row)

/-- [large_engine::places::from_wires]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.from_wires
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : program.To) (values : base.Planes B Clause0_Word)
  (wires : base.Planes B Clause0_Word) (a : Std.U64) :
  Result (base.Planes B Clause0_Word)
  := do
  let r ← baseBaseInst.RING
  let lanes ← base.Ring.lanes r
  let row ← base.Planes.new baseBaseInst 1#usize values.count
  places.from_wires_loop0 baseBaseInst
    { start := 0#usize, «end» := values.planes } «to» values wires a
    values.count lanes row

/-- [large_engine::places::carry]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.carry
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : program.To) (values : base.Planes B Clause0_Word)
  (wires : base.Planes B Clause0_Word) (into_wires : Bool) (a : Std.U64) :
  Result ((base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
  := do
  if into_wires
  then
    let wires1 ← places.to_wires baseBaseInst «to» values wires a
    ok (values, wires1)
  else
    let values1 ← places.from_wires baseBaseInst «to» values wires a
    ok (values1, wires)

/-- [large_engine::places::image]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.image_loop0.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes base.Small Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes
    base.Small Std.U32)) (base.Planes base.Small Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out.data i
    let i2 ← lift (UScalar.cast .U32 i1)
    let v1 := index_mut_back i2
    ok (cont (iter1, { out with data := v1 }))

/-- [large_engine::places::image]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.image_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (out : base.Planes base.Small Std.U32) :
  Result (base.Planes base.Small Std.U32)
  := do
  loop
    (fun (iter1, out1) => places.image_loop0.body v iter1 out1)
    (iter, out)

/-- [large_engine::places::image]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.image_loop1.body
  (v : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes base.Wide Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes
    base.Wide Std.U64)) (base.Planes base.Wide Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.data i
    let i2 ← lift (UScalar.cast .U64 i1)
    let v1 := index_mut_back i2
    ok (cont (iter1, { out with data := v1 }))

/-- [large_engine::places::image]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.image_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (out : base.Planes base.Wide Std.U64) :
  Result (base.Planes base.Wide Std.U64)
  := do
  loop
    (fun (iter1, out1) => places.image_loop1.body v iter1 out1)
    (iter, out)

/-- [large_engine::places::image]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.image (x : base.Data) : Result base.Data := do
  match x with
  | base.Data.None => ok base.Data.None
  | base.Data.Bit _ => ok base.Data.None
  | base.Data.Small _ => ok base.Data.None
  | base.Data.Wide x1 =>
    let out ←
      base.Planes.new base.Small.Insts.Large_engineBaseBaseU32 x1.planes
        x1.count
    let i := alloc.vec.Vec.len x1.data
    let out1 ← places.image_loop0 { start := 0#usize, «end» := i } x1.data out
    ok (base.Data.Small out1)
  | base.Data.Q _ => ok base.Data.None
  | base.Data.Huge x1 =>
    let out ←
      base.Planes.new base.Wide.Insts.Large_engineBaseBaseU64 x1.planes
        x1.count
    let i := alloc.vec.Vec.len x1.data
    let out1 ← places.image_loop1 { start := 0#usize, «end» := i } x1.data out
    ok (base.Data.Wide out1)

/-- [large_engine::places::seat]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.seat
  («to» : program.To) (count : Std.Usize) (v : Std.Usize) (t : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  match «to» with
  | program.To.Rows =>
    let i ← v / 4#usize
    let i1 ← v % 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + t
    ok (i, i3)
  | program.To.Plain =>
    let i ← v / 4#usize
    let i1 ← v % 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + t
    ok (i, i3)
  | program.To.Slots =>
    let i ← v / 4#usize
    let i1 ← v % 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + t
    ok (i, i3)
  | program.To.Equal =>
    let i ← v / 4#usize
    let i1 ← v % 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + t
    ok (i, i3)
  | program.To.Same _ =>
    let i ← v / 4#usize
    let i1 ← v % 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + t
    ok (i, i3)
  | program.To.Load =>
    let i ← v / 4#usize
    let i1 ← v % 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + t
    ok (i, i3)
  | program.To.Packed =>
    let i ← v / 4#usize
    let i1 ← v % 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + t
    ok (i, i3)
  | program.To.Coordinates per =>
    let i ← v / 4#usize
    let i1 ← 8#usize * i
    let i2 ← t % per
    let i3 ← i1 + i2
    let i4 ← v % 4#usize
    let i5 ← i4 * count
    let i6 ← i5 + t
    let i7 ← i6 / per
    ok (i3, i7)
  | program.To.Level => let i ← t % 8#usize
                        let i1 ← t / 8#usize
                        ok (i, i1)

/-- [large_engine::places::seats]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.seats_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : program.To) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (t : Array Std.U64 15#usize) (r : Std.Usize) (s : Std.Usize)
  (lane : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some i2 =>
    let c ← i2 / i1
    let k ← i2 % i1
    let b ← program.To.wide «to»
    let «by» ←
      if b
      then do
           let i3 ← r % 8#usize
           let i4 ← i3 + c
           Array.index_usize t i4
      else Array.index_usize lane c
    let i3 ← r * i1
    let i4 ← i3 + k
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 i4
    let i6 ← 8#usize * s
    let i7 ← i6 + c
    let s1 ←
      base.Matrix.row { rows := i, cols := i1, «at» := v, high := v1 } i7
    let i8 ← Slice.index_usize s1 k
    let i9 ← baseBaseInst.mul «by» i8
    let i10 ← baseBaseInst.add i5 i9
    let i11 ← r * i1
    let i12 ← i11 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v2 i12
    let v3 := index_mut_back i10
    ok (cont (iter1, v3))

/-- [large_engine::places::seats]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.seats_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («to» : program.To) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (t : Array Std.U64 15#usize) (v2 : alloc.vec.Vec Std.U64) (r : Std.Usize)
  (s : Std.Usize) (lane : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v3) => places.seats_loop0_loop0.body baseBaseInst «to» i i1 v
      v1 t r s lane iter1 v3)
    (iter, v2)

/-- [large_engine::places::seats]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.seats_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : program.To) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (t : Array Std.U64 15#usize) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some r =>
    let b ← program.To.wide «to»
    let s ← if b
            then r / 8#usize
            else ok r
    let lane ← points.lane_out baseBaseInst 0#usize
    let i2 ← 8#usize * i1
    let v3 ←
      places.seats_loop0_loop0 baseBaseInst { start := 0#usize, «end» := i2 }
        «to» i i1 v v1 t v2 r s lane
    ok (cont (iter1, v3))

/-- [large_engine::places::seats]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.seats_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («to» : program.To) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (t : Array Std.U64 15#usize) (v2 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v3) => places.seats_loop0.body baseBaseInst «to» i i1 v v1 t
      iter1 v3)
    (iter, v2)

/-- [large_engine::places::seats]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.seats
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) («to» : program.To)
  (weights : Slice (Array Std.U64 8#usize)) :
  Result base.Matrix
  := do
  let i := Slice.len weights
  let i1 ← i / terms.slots
  let all ← points.expand baseBaseInst weights i1
  let t ← points.traces baseBaseInst
  let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Level
  let slots ← if b
              then ok 1#usize
              else ok terms.slots
  let b1 ← program.To.wide «to»
  let slots1 ← if b1
               then 8#usize * slots
               else ok slots
  let out ← base.Matrix.new slots1 all.cols
  let v ←
    places.seats_loop0 baseBaseInst { start := 0#usize, «end» := out.rows }
      «to» all.rows all.cols all.at all.high t out.at
  ok { out with «at» := v }

/-- [large_engine::places::star]: loop body 3:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.star_loop0_loop0_loop0_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star)
  (twice : base.Planes B Clause0_Clause0_Word) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (left : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some c =>
    let (s, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst.BaseInst left c
    let s1 ← base.Planes.plane baseHeldInst.BaseInst twice c
    let s2 ← baseHeldInst.BaseInst.add_lanes s 0#usize s1 i star.period
    let left1 := plane_mut_back s2
    ok (cont (iter1, left1))

/-- [large_engine::places::star]: loop 3:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.star_loop0_loop0_loop0_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star)
  (iter : core.ops.range.Range Std.Usize)
  (left : base.Planes B Clause0_Clause0_Word)
  (twice : base.Planes B Clause0_Clause0_Word) (i : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, left1) => places.star_loop0_loop0_loop0_loop0.body
      baseHeldInst star twice i iter1 left1)
    (iter, left)

/-- [large_engine::places::star]: loop body 5:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.star_loop0_loop0_loop0_loop1_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (left : base.Planes B Clause0_Clause0_Word)
  (v : alloc.vec.Vec Clause0_Clause0_Word) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some c =>
    let i ← c + d
    let (s, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst.BaseInst long i
    let s1 ← base.Planes.plane baseHeldInst.BaseInst left c
    let s2 := alloc.vec.Vec.deref v
    let s3 ← baseHeldInst.BaseInst.add_product s s1 s2
    let long1 := plane_mut_back s3
    ok (cont (iter1, long1))

/-- [large_engine::places::star]: loop 5:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.star_loop0_loop0_loop0_loop1_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (v : alloc.vec.Vec Clause0_Clause0_Word) (d : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => places.star_loop0_loop0_loop0_loop1_loop0.body
      baseHeldInst left v d iter1 long1)
    (iter, long)

/-- [large_engine::places::star]: loop body 4:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.star_loop0_loop0_loop0_loop1.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star)
  (s : base.Planes B Clause0_Clause0_Word) (w : Std.Usize)
  (left : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word)) ((base.Planes
    B Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) ×
    (base.Planes B Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, long, right))
  | some d =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut right.data)
    let s2 ← base.Planes.plane baseHeldInst.BaseInst s d
    let i1 ← «at» + i
    let i2 ← i1 % s.count
    let i3 ← baseHeldInst.BaseInst.get s2 i2
    let s3 ← baseHeldInst.BaseInst.fill s1 star.period i3
    let v := deref_mut_back s3
    let long1 ←
      places.star_loop0_loop0_loop0_loop1_loop0 baseHeldInst
        { start := 0#usize, «end» := w } long left v d
    ok (cont (iter1, long1, { right with data := v }))

/-- [large_engine::places::star]: loop 4:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.star_loop0_loop0_loop0_loop1
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star)
  (iter : core.ops.range.Range Std.Usize)
  (s : base.Planes B Clause0_Clause0_Word) (w : Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize)
  (i : Std.Usize) :
  Result ((base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, long1, right1) => places.star_loop0_loop0_loop0_loop1.body
      baseHeldInst star s w left «at» i iter1 long1 right1)
    (iter, long, right)

/-- [large_engine::places::star]: loop body 2:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.star_loop0_loop0_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star) (w : Std.Usize)
  («at» : Std.Usize) (twice : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (s : base.Planes B Clause0_Clause0_Word)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) × (base.Planes
    B Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word))
    ((base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) × (base.Planes
    B Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, long, left, right))
  | some i =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut left.data)
    let t ←
      baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s2 ←
      core.slice.Slice.fill
        baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
        s1 t
    let v := deref_mut_back s2
    let left1 ←
      places.star_loop0_loop0_loop0_loop0 baseHeldInst star
        { start := 0#usize, «end» := w } { left with data := v } twice i
    let (s3, long1, right1) ←
      places.star_loop0_loop0_loop0_loop1 baseHeldInst star
        { start := 0#usize, «end» := w } s w long left1 right «at» i
    ok (cont (iter1, s3, long1, left1, right1))

/-- [large_engine::places::star]: loop 2:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.star_loop0_loop0_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star)
  (iter : core.ops.range.Range Std.Usize)
  (s : base.Planes B Clause0_Clause0_Word) (w : Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize)
  (twice : base.Planes B Clause0_Clause0_Word) :
  Result ((base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) × (base.Planes
    B Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, s1, long1, left1, right1) =>
      places.star_loop0_loop0_loop0.body baseHeldInst star w «at» twice iter1
      s1 long1 left1 right1)
    (iter, s, long, left, right)

/-- [large_engine::places::star]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.star_loop0_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star) (i : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) (w : Std.Usize) (set : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : base.Planes B Clause0_Clause0_Word)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) × (base.Planes
    B Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word))
    ((base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) × (base.Planes
    B Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, long, left, right))
  | some l =>
    let i1 ← set * i
    let i2 ← i1 + l
    let «at» ← i2 * star.period
    let i3 ← 2#usize * star.period
    let twice ← base.Planes.new baseHeldInst.BaseInst w i3
    let run1 ← base.Planes.part baseHeldInst.BaseInst x «at» star.period
    let minus ← base.Planes.new baseHeldInst.BaseInst w star.period
    let i4 ← baseHeldInst.BaseInst.neg 1#u64
    let minus1 ← base.Planes.add_scaled baseHeldInst.BaseInst minus run1 i4
    let twice1 ← base.Planes.add_at baseHeldInst.BaseInst twice 0#usize run1
    let twice2 ←
      base.Planes.add_at baseHeldInst.BaseInst twice1 star.period minus1
    let (s1, long1, left1, right1) ←
      places.star_loop0_loop0_loop0 baseHeldInst star
        { start := 0#usize, «end» := star.period } s w long left right «at»
        twice2
    ok (cont (iter1, s1, long1, left1, right1))

/-- [large_engine::places::star]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.star_loop0_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word)
  (s : base.Planes B Clause0_Clause0_Word) (w : Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) (set : Std.Usize) :
  Result ((base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) × (base.Planes
    B Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, s1, long1, left1, right1) => places.star_loop0_loop0.body
      baseHeldInst star i x w set iter1 s1 long1 left1 right1)
    (iter, s, long, left, right)

/-- [large_engine::places::star]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.star_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star) (i : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : base.Planes B Clause0_Clause0_Word)
  (out : base.Planes B Clause0_Clause0_Word)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) × (base.Planes
    B Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word) ×
    (base.Planes B Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut long.data)
    let t ←
      baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s2 ←
      core.slice.Slice.fill
        baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
        s1 t
    let v := deref_mut_back s2
    let (s3, long1, left1, right1) ←
      places.star_loop0_loop0 baseHeldInst star
        { start := 0#usize, «end» := i } i x s w { long with data := v } left
        right set
    let i1 ← set * star.period
    let p ← points.lower baseHeldInst.BaseInst long1
    let out1 ← base.Planes.add_at baseHeldInst.BaseInst out i1 p
    ok (cont (iter1, s3, out1, long1, left1, right1))

/-- [large_engine::places::star]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.star_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (star : program.Star)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word)
  (s : base.Planes B Clause0_Clause0_Word) (w : Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word)
  (long : base.Planes B Clause0_Clause0_Word)
  (left : base.Planes B Clause0_Clause0_Word)
  (right : base.Planes B Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, s1, out1, long1, left1, right1) => places.star_loop0.body
      baseHeldInst star i x w iter1 s1 out1 long1 left1 right1)
    (iter, s, out, long, left, right)

/-- [large_engine::places::star]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.star
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (points1 : Slice base.Data) (star : program.Star)
  (count : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let i := star.x
  let d ← Slice.index_usize points1 i
  let x ← base.seen baseHeldInst d
  let i1 := star.s
  let d1 ← Slice.index_usize points1 i1
  let s ← base.seen baseHeldInst d1
  let r ← baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let out ← base.Planes.new baseHeldInst.BaseInst w count
  let i2 ← 2#usize * w
  let i3 ← i2 - 1#usize
  let long ← base.Planes.new baseHeldInst.BaseInst i3 star.period
  let left ← base.Planes.new baseHeldInst.BaseInst w star.period
  let right ← base.Planes.new baseHeldInst.BaseInst 1#usize star.period
  let i4 ← count / star.period
  places.star_loop0 baseHeldInst star { start := 0#usize, «end» := i4 }
    star.runs x s w out long left right

/-- [large_engine::places::form]: loop body 2:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.form_loop0_loop0_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (x : base.Planes B Clause0_Clause0_Word)
  (y : base.Planes B Clause0_Clause0_Word) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some d =>
    let i ← c + d
    let (s, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst.BaseInst long i
    let s1 ← base.Planes.plane baseHeldInst.BaseInst x c
    let s2 ← base.Planes.plane baseHeldInst.BaseInst y d
    let s3 ← baseHeldInst.BaseInst.add_product s s1 s2
    let long1 := plane_mut_back s3
    ok (cont (iter1, long1))

/-- [large_engine::places::form]: loop 2:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.form_loop0_loop0_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Word)
  (y : base.Planes B Clause0_Clause0_Word) (c : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => places.form_loop0_loop0_loop0.body baseHeldInst x y
      c iter1 long1)
    (iter, long)

/-- [large_engine::places::form]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.form_loop0_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (w : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word)
  (y : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some c =>
    let long1 ←
      places.form_loop0_loop0_loop0 baseHeldInst
        { start := 0#usize, «end» := w } long x y c
    ok (cont (iter1, long1))

/-- [large_engine::places::form]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.form_loop0_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize) (w : Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Word)
  (y : base.Planes B Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => places.form_loop0_loop0.body baseHeldInst w x y
      iter1 long1)
    (iter, long)

/-- [large_engine::places::form]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.form_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (points1 : Slice base.Data)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some i =>
    let (w1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let d ← Slice.index_usize points1 w1
    let x ← base.seen baseHeldInst d
    let (_, w2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let d1 ← Slice.index_usize points1 w2
    let y ← base.seen baseHeldInst d1
    let long1 ←
      places.form_loop0_loop0 baseHeldInst { start := 0#usize, «end» := w } w
        long x y
    ok (cont (iter1, long1))

/-- [large_engine::places::form]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.form_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (points1 : Slice base.Data) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (w : Std.Usize) (long : base.Planes B Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => places.form_loop0.body baseHeldInst points1 v w
      iter1 long1)
    (iter, long)

/-- [large_engine::places::form]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.form
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (points1 : Slice base.Data) (form : program.Form)
  (count : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  match form.star with
  | none =>
    let r ← baseHeldInst.BaseInst.RING
    let w ← base.Ring.planes r
    let i ← 2#usize * w
    let i1 ← i - 1#usize
    let long ← base.Planes.new baseHeldInst.BaseInst i1 count
    let i2 := alloc.vec.Vec.len form.products
    let long1 ←
      places.form_loop0 baseHeldInst { start := 0#usize, «end» := i2 } points1
        form.products w long
    let out ← points.lower baseHeldInst.BaseInst long1
    match form.linear with
    | none => ok out
    | some linear =>
      let d ← Slice.index_usize points1 linear
      let p ← base.seen baseHeldInst d
      base.Planes.add_scaled baseHeldInst.BaseInst out p 1#u64
  | some x => places.star baseHeldInst points1 x count

/-- [large_engine::places::derive_on]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.derive_on_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (points1 : Slice base.Data)
  (parts : alloc.vec.Vec (program.Wire × Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U64)) parts i
    let d ← Slice.index_usize points1 w
    let p ← base.seen baseHeldInst d
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U64)) parts i
    let i2 ← baseHeldInst.BaseInst.of i1
    let out1 ← base.Planes.add_scaled baseHeldInst.BaseInst out p i2
    ok (cont (iter1, out1))

/-- [large_engine::places::derive_on]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.derive_on_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (points1 : Slice base.Data) (parts : alloc.vec.Vec (program.Wire × Std.U64))
  (out : base.Planes B Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => places.derive_on_loop0.body baseHeldInst points1
      parts iter1 out1)
    (iter, out)

/-- [large_engine::places::derive_on]: loop body 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.derive_on_loop1.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (v : alloc.vec.Vec program.Node)
  (points1 : Slice base.Data) (parts : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × Std.Usize) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        parts i
    let d ← Slice.index_usize points1 w
    let p ← base.seen baseHeldInst d
    let out1 ← base.Planes.add_at baseHeldInst.BaseInst out «at» p
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        parts i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v w1
    let at1 ← «at» + n.count
    ok (cont (iter1, out1, at1))

/-- [large_engine::places::derive_on]: loop 1:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.derive_on_loop1
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.Node) (points1 : Slice base.Data)
  (parts : alloc.vec.Vec program.Wire)
  (out : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, out1, at1) => places.derive_on_loop1.body baseHeldInst v
      points1 parts iter1 out1 at1)
    (iter, out, «at»)

/-- [large_engine::places::derive_on]: loop body 2:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.derive_on_loop2.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (count : Std.Usize)
  (lanes : alloc.vec.Vec (Std.Usize × Bool))
  (x : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / count
    let s ← base.Planes.plane baseHeldInst.BaseInst x i1
    let i2 ← i % count
    let (i3, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) lanes i2
    let value ← baseHeldInst.BaseInst.get s i3
    let lane ← i % count
    let i4 ← i / count
    let (s1, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst.BaseInst out i4
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) lanes lane
    if b
    then
      let value1 ← baseHeldInst.BaseInst.neg value
      let s2 ← baseHeldInst.BaseInst.put s1 lane value1
      let out1 := plane_mut_back s2
      ok (cont (iter1, out1))
    else
      let s2 ← baseHeldInst.BaseInst.put s1 lane value
      let out1 := plane_mut_back s2
      ok (cont (iter1, out1))

/-- [large_engine::places::derive_on]: loop 2:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.derive_on_loop2
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) (lanes : alloc.vec.Vec (Std.Usize × Bool))
  (x : base.Planes B Clause0_Clause0_Word)
  (out : base.Planes B Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => places.derive_on_loop2.body baseHeldInst count lanes
      x iter1 out1)
    (iter, out)

/-- [large_engine::places::derive_on]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.derive_on
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (plan : program.Plan) (points1 : Slice base.Data)
  (node : Std.Usize) :
  Result base.Data
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes node
  let r ← baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes node
  match n1.op with
  | program.Op.Drawn _ => ok base.Data.None
  | program.Op.Given => ok base.Data.None
  | program.Op.Chosen _ => ok base.Data.None
  | program.Op.Kept _ => ok base.Data.None
  | program.Op.Root _ => ok base.Data.None
  | program.Op.Iota _ => ok base.Data.None
  | program.Op.Sum parts constant =>
    let out ← base.Planes.new baseHeldInst.BaseInst w n.count
    let (s, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst.BaseInst out 0#usize
    let i ← baseHeldInst.BaseInst.of constant
    let s1 ← baseHeldInst.BaseInst.fill s n.count i
    let i1 := alloc.vec.Vec.len parts
    let out1 := plane_mut_back s1
    let out2 ←
      places.derive_on_loop0 baseHeldInst { start := 0#usize, «end» := i1 }
        points1 parts out1
    baseHeldInst.hold out2
  | program.Op.Parity x =>
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes x
    match n2.ring with
    | base.Ring.Bit =>
      let d ← Slice.index_usize points1 x
      let p ← base.seen base.Bit.Insts.Large_engineBaseHeldU64 d
      let p1 ← supply.parity base.Bit.Insts.Large_engineBaseBaseU64 p
      ok (base.Data.Bit p1)
    | base.Ring.Small =>
      let d ← Slice.index_usize points1 x
      let p ← base.seen base.Small.Insts.Large_engineBaseHeldU32 d
      let p1 ← supply.parity base.Small.Insts.Large_engineBaseBaseU32 p
      ok (base.Data.Bit p1)
    | base.Ring.Wide =>
      let d ← Slice.index_usize points1 x
      let p ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 d
      let p1 ← supply.parity base.Wide.Insts.Large_engineBaseBaseU64 p
      ok (base.Data.Bit p1)
    | base.Ring.Q =>
      let d ← Slice.index_usize points1 x
      let p ← base.seen base.Q.Insts.Large_engineBaseHeldU32 d
      let p1 ← supply.parity base.Q.Insts.Large_engineBaseBaseU32 p
      ok (base.Data.Bit p1)
    | base.Ring.Huge =>
      let d ← Slice.index_usize points1 x
      let p ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 d
      let p1 ← supply.parity base.Wide.Insts.Large_engineBaseBaseU64 p
      ok (base.Data.Bit p1)
  | program.Op.Cast x => let d ← Slice.index_usize points1 x
                         places.image d
  | program.Op.Part x «from» =>
    let d ← Slice.index_usize points1 x
    let p ← base.seen baseHeldInst d
    let p1 ← base.Planes.part baseHeldInst.BaseInst p «from» n.count
    baseHeldInst.hold p1
  | program.Op.Join parts =>
    let out ← base.Planes.new baseHeldInst.BaseInst w n.count
    let i := alloc.vec.Vec.len parts
    let out1 ←
      places.derive_on_loop1 baseHeldInst { start := 0#usize, «end» := i }
        plan.nodes points1 parts out 0#usize
    baseHeldInst.hold out1
  | program.Op.Pick x lanes =>
    let d ← Slice.index_usize points1 x
    let x1 ← base.seen baseHeldInst d
    let out ← base.Planes.new baseHeldInst.BaseInst w n.count
    let i ← w * n.count
    let out1 ←
      places.derive_on_loop2 baseHeldInst { start := 0#usize, «end» := i }
        n.count lanes x1 out
    baseHeldInst.hold out1

/-- [large_engine::places::derived]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.derived
  (plan : program.Plan) (points1 : Slice base.Data) (node : Std.Usize) :
  Result base.Data
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes node
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq n.ring base.Ring.Huge
  if b
  then
    places.derive_on base.Huge.Insts.Large_engineBaseHeldU128 plan points1 node
  else
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes node
    match n1.ring with
    | base.Ring.Bit =>
      places.derive_on base.Bit.Insts.Large_engineBaseHeldU64 plan points1 node
    | base.Ring.Small =>
      places.derive_on base.Small.Insts.Large_engineBaseHeldU32 plan points1
        node
    | base.Ring.Wide =>
      places.derive_on base.Wide.Insts.Large_engineBaseHeldU64 plan points1
        node
    | base.Ring.Q =>
      places.derive_on base.Q.Insts.Large_engineBaseHeldU32 plan points1 node
    | base.Ring.Huge =>
      places.derive_on base.Wide.Insts.Large_engineBaseHeldU64 plan points1
        node

/-- [large_engine::places::derive]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.derive_loop.body
  (t : points.Terms) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool) (round : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (points1 : Slice base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice base.Data))
    (Slice base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points1)
  | some i1 =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i1
    if n.ready <= round
    then
      let d ← Slice.index_usize points1 i1
      let b2 : Bool ←
        match d with
        | base.Data.None => ok true
        | base.Data.Bit _ => ok false
        | base.Data.Small _ => ok false
        | base.Data.Wide _ => ok false
        | base.Data.Q _ => ok false
        | base.Data.Huge _ => ok false
      if b2
      then
        let d1 ←
          places.derived
            {
              terms := t,
              nodes := v,
              steps := v1,
              pools := v2,
              last := i,
              tests := v3,
              groups := b,
              values := b1
            } points1 i1
        let (d2, index_mut_back) ← Slice.index_mut_usize points1 i1
        let points2 := index_mut_back d2
        let s ← Slice.update points2 i1 d1
        ok (cont (iter1, s))
      else ok (cont (iter1, points1))
    else ok (cont (iter1, points1))

/-- [large_engine::places::derive]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.derive_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (round : Std.Usize) :
  Result (Slice base.Data)
  := do
  loop
    (fun (iter1, points2) => places.derive_loop.body t v v1 v2 i v3 b b1 round
      iter1 points2)
    (iter, points1)

/-- [large_engine::places::derive]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.derive
  (plan : program.Plan) (points1 : Slice base.Data) (round : Std.Usize) :
  Result (Slice base.Data)
  := do
  let i := alloc.vec.Vec.len plan.nodes
  places.derive_loop { start := 0#usize, «end» := i } plan.terms plan.nodes
    plan.steps plan.pools plan.last plan.tests plan.groups plan.values points1
    round

/-- [large_engine::places::{impl core::clone::Clone for large_engine::places::Stage}::clone]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.Stage.Insts.CoreCloneClone.clone
  (self : places.Stage) : Result places.Stage := do
  ok self

/-- Trait implementation: [large_engine::places::{impl core::clone::Clone for large_engine::places::Stage}]
    Source: 'large-engine/src/places.rs' -/
@[reducible]
def _root_.large_engine.places.Stage.Insts.CoreCloneClone : core.clone.Clone places.Stage := {
  clone := places.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::places::{impl core::marker::Copy for large_engine::places::Stage}]
    Source: 'large-engine/src/places.rs' -/
@[reducible]
def _root_.large_engine.places.Stage.Insts.CoreMarkerCopy : core.marker.Copy places.Stage := {
  cloneInst := places.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::places::{impl core::marker::StructuralPartialEq for large_engine::places::Stage}]
    Source: 'large-engine/src/places.rs' -/
@[reducible]
def _root_.large_engine.places.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq places.Stage := {
}

/-- [large_engine::places::{impl core::cmp::PartialEq<large_engine::places::Stage> for large_engine::places::Stage}::eq]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : places.Stage) (other : places.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | places.Stage.Deal => ok true
    | places.Stage.Places => ok true
    | places.Stage.Notes => ok true
    | places.Stage.Level __self_0 =>
      match other with
      | places.Stage.Deal => ok true
      | places.Stage.Places => ok true
      | places.Stage.Notes => ok true
      | places.Stage.Level __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | places.Stage.Echo => ok true
      | places.Stage.Form => ok true
      | places.Stage.Blind => ok true
      | places.Stage.Last => ok true
      | places.Stage.Over => ok true
    | places.Stage.Echo => ok true
    | places.Stage.Form => ok true
    | places.Stage.Blind => ok true
    | places.Stage.Last => ok true
    | places.Stage.Over => ok true
  else ok false

/-- Trait implementation: [large_engine::places::{impl core::cmp::PartialEq<large_engine::places::Stage> for large_engine::places::Stage}]
    Source: 'large-engine/src/places.rs' -/
@[reducible]
impl_def places.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq
  places.Stage places.Stage := {
  eq := places.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    places.Stage.Insts.CoreCmpPartialEqStage
}

/-- [large_engine::places::{impl core::cmp::Eq for large_engine::places::Stage}::assert_fields_are_eq]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : places.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::places::{impl core::cmp::Eq for large_engine::places::Stage}]
    Source: 'large-engine/src/places.rs' -/
@[reducible]
def _root_.large_engine.places.Stage.Insts.CoreCmpEq : core.cmp.Eq places.Stage := {
  partialEqInst := places.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq := places.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::places::stage]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.stage
  (plan : program.Plan) (r : Std.Usize) : Result places.Stage := do
  let notes ← plan.last + 1#usize
  let «end» ← program.Plan.rounds plan
  if r = 1#usize
  then ok places.Stage.Deal
  else
    if r < notes
    then ok places.Stage.Places
    else
      if r = notes
      then ok places.Stage.Notes
      else
        let i ← r + 3#usize
        if i < «end»
        then
          let i1 ← r - notes
          let i2 ← i1 - 1#usize
          ok (places.Stage.Level i2)
        else
          if r <= «end»
          then
            let i1 ← «end» - r
            Array.index_usize
              (Array.make 4#usize [
                places.Stage.Last, places.Stage.Blind, places.Stage.Form,
                places.Stage.Echo
                ]) i1
          else ok places.Stage.Over

/-- [large_engine::places::shown]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.shown_loop.body
  (t : points.Terms) (v : alloc.vec.Vec program.Test)
  (iter : core.ops.range.Range Std.Usize) (stage : places.Stage)
  (out : alloc.vec.Vec (base.Ring × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × places.Stage ×
    (alloc.vec.Vec (base.Ring × Std.Usize × Std.Usize))) (alloc.vec.Vec
    (base.Ring × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v i
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v i
    match t2.rows with
    | none => ok (cont (iter1, stage, out))
    | some rows =>
      match stage with
      | places.Stage.Deal => ok (cont (iter1, places.Stage.Deal, out))
      | places.Stage.Places => ok (cont (iter1, places.Stage.Places, out))
      | places.Stage.Notes => ok (cont (iter1, places.Stage.Notes, out))
      | places.Stage.Level l =>
        let i1 := alloc.vec.Vec.len rows.blocks
        if l < i1
        then
          let i2 ← base.Ring.degree t1.ring
          let i3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) rows.blocks l
          let i4 ← 2#usize * i3
          let i5 ← i4 - 2#usize
          let i6 ← i2 * i5
          let out1 ← alloc.vec.Vec.push out (t1.ring, 1#usize, i6)
          ok (cont (iter1, stage, out1))
        else ok (cont (iter1, stage, out))
      | places.Stage.Echo => ok (cont (iter1, places.Stage.Echo, out))
      | places.Stage.Form =>
        let i1 ← base.Ring.planes t1.ring
        let i2 ← t.slots * i1
        let i3 ← base.Ring.degree t1.ring
        let out1 ← alloc.vec.Vec.push out (t1.ring, i2, i3)
        ok (cont (iter1, places.Stage.Form, out1))
      | places.Stage.Blind =>
        let i1 ← base.Ring.degree t1.ring
        let out1 ← alloc.vec.Vec.push out (t1.ring, 1#usize, i1)
        ok (cont (iter1, places.Stage.Blind, out1))
      | places.Stage.Last => ok (cont (iter1, places.Stage.Last, out))
      | places.Stage.Over => ok (cont (iter1, places.Stage.Over, out))

/-- [large_engine::places::shown]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.shown_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms)
  (v : alloc.vec.Vec program.Test) (stage : places.Stage)
  (out : alloc.vec.Vec (base.Ring × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (base.Ring × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, stage1, out1) => places.shown_loop.body t v iter1 stage1 out1)
    (iter, stage, out)

/-- [large_engine::places::shown]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.shown
  (plan : program.Plan) (stage : places.Stage) :
  Result (alloc.vec.Vec (base.Ring × Std.Usize × Std.Usize))
  := do
  let i := alloc.vec.Vec.len plan.tests
  places.shown_loop { start := 0#usize, «end» := i } plan.terms plan.tests
    stage (alloc.vec.Vec.new (base.Ring × Std.Usize × Std.Usize))

/-- [large_engine::places::listed]: loop body 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop_body]
def _root_.large_engine.places.listed_loop.body
  (t : points.Terms) (v : alloc.vec.Vec program.Test) (stage : places.Stage)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec list.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.Part)) (alloc.vec.Vec list.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v i
    let form ←
      places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Form
    if form
    then
      let degree ← points.Terms.degree t
      let i1 ← base.Ring.degree t1.ring
      let i2 ← base.Ring.planes t1.ring
      let i3 ← i1 / i2
      let out1 ←
        alloc.vec.Vec.push out ({ ring := t1.ring, count := i3, degree } :
          list.Part)
      ok (cont (iter1, out1))
    else
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Test) v i
      let b := core.option.Option.is_some t2.rows
      if b
      then
        let i1 ← base.Ring.degree t1.ring
        let i2 ← base.Ring.planes t1.ring
        let i3 ← i1 / i2
        let out1 ←
          alloc.vec.Vec.push out
            ({ ring := t1.ring, count := i3, degree := t.f } : list.Part)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [large_engine::places::listed]: loop 0:
    Source: 'large-engine/src/places.rs' -/
@[rust_loop]
def _root_.large_engine.places.listed_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms)
  (v : alloc.vec.Vec program.Test) (stage : places.Stage)
  (out : alloc.vec.Vec list.Part) :
  Result (alloc.vec.Vec list.Part)
  := do
  loop
    (fun (iter1, out1) => places.listed_loop.body t v stage iter1 out1)
    (iter, out)

/-- [large_engine::places::listed]:
    Source: 'large-engine/src/places.rs' -/
def _root_.large_engine.places.listed
  (plan : program.Plan) (stage : places.Stage) :
  Result (alloc.vec.Vec list.Part)
  := do
  let i := alloc.vec.Vec.len plan.tests
  places.listed_loop { start := 0#usize, «end» := i } plan.terms plan.tests
    stage (alloc.vec.Vec.new list.Part)

end large_engine
