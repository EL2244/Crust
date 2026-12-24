-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::probe::ones]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.ones_loop.body
  (rings : Slice program.Ring) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (program.Ring × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Ring × Std.Usize))) (alloc.vec.Vec (program.Ring × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ← Slice.index_usize rings i
    let out1 ← alloc.vec.Vec.push out (r, 1#usize)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::probe::ones]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.ones_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (out : alloc.vec.Vec (program.Ring × Std.Usize)) :
  Result (alloc.vec.Vec (program.Ring × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => firm.probe.ones_loop.body rings iter1 out1)
    (iter, out)

/-- [seed_engine::firm::probe::ones]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.ones
  (rings : Slice program.Ring) :
  Result (alloc.vec.Vec (program.Ring × Std.Usize))
  := do
  let i := Slice.len rings
  firm.probe.ones_loop { start := 0#usize, «end» := i } rings
    (alloc.vec.Vec.new (program.Ring × Std.Usize))

/-- [seed_engine::firm::probe::vector]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.vector
  (e : small.Small) (drawn : Slice firm.sweep.Drawn)
  (number : Array Std.Usize 5#usize) (p : (program.Ring × Std.Usize))
  («at» : Std.Usize) :
  Result store.Data
  := do
  let (ring, count) := p
  if count = 0#usize
  then ok store.Data.None
  else
    let («class», _) ← firm.sweep.class ring
    let i ← Array.index_usize number «class»
    let d ← Slice.index_usize drawn i
    firm.sweep.Drawn.take d e (ring, count, «class» < 3#usize) «at» (some
      firm.sweep.Units.ONE)

/-- [seed_engine::firm::probe::job]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.job
  («class» : Std.Usize) (len : Std.Usize) (p : (program.Family × Bool))
  (table : Std.Usize) («at» : Std.Usize) :
  Result firm.sweep.Job
  := do
  let (family1, own) := p
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ len ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok
    {
      «class»,
      family := family1,
      table,
      «at»,
      lens := ret,
      step := firm.sweep.Units.ONE,
      own
    }

/-- [seed_engine::firm::probe::classes]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.classes_loop.body
  (next : Array Std.Usize 5#usize) (family1 : program.Family)
  (iter : core.ops.range.Range Std.Usize) (jobs : alloc.vec.Vec firm.sweep.Job)
  (number : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.sweep.Job) × (Array Std.Usize 5#usize)) ((alloc.vec.Vec
    firm.sweep.Job) × (Array Std.Usize 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (jobs, number))
  | some «class» =>
    let i := alloc.vec.Vec.len jobs
    let (_, index_mut_back) ← Array.index_mut_usize number «class»
    let i1 ← Array.index_usize next «class»
    if i1 > 0#usize
    then
      let i2 ← Array.index_usize next «class»
      let i3 ← Array.index_usize firm.sweep.EACH «class»
      let i4 ← i3 * «class»
      let i5 ← firm.sweep.RANGE
      let i6 ← i4 * i5
      let j ← firm.probe.job «class» i2 (family1, false) 0#usize i6
      let jobs1 ← alloc.vec.Vec.push jobs j
      let a := index_mut_back i
      ok (cont (iter1, jobs1, a))
    else let a := index_mut_back i
         ok (cont (iter1, jobs, a))

/-- [seed_engine::firm::probe::classes]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.classes_loop
  (iter : core.ops.range.Range Std.Usize) (next : Array Std.Usize 5#usize)
  (family1 : program.Family) (jobs : alloc.vec.Vec firm.sweep.Job)
  (number : Array Std.Usize 5#usize) :
  Result ((alloc.vec.Vec firm.sweep.Job) × (Array Std.Usize 5#usize))
  := do
  loop
    (fun (iter1, jobs1, number1) => firm.probe.classes_loop.body next family1
      iter1 jobs1 number1)
    (iter, jobs, number)

/-- [seed_engine::firm::probe::classes]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.classes
  (next : Array Std.Usize 5#usize) (family1 : program.Family) :
  Result ((alloc.vec.Vec firm.sweep.Job) × (Array Std.Usize 5#usize))
  := do
  let number := Array.repeat 5#usize 0#usize
  firm.probe.classes_loop { start := 0#usize, «end» := 5#usize } next family1
    (alloc.vec.Vec.new firm.sweep.Job) number

/-- [seed_engine::firm::probe::placed]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.placed_loop.body
  (e : small.Small) (asks : Slice (program.Ring × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (next : Array Std.Usize 5#usize)
  («at» : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    5#usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) × (Array
    Std.Usize 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», next))
  | some i =>
    let (ring, count) ← Slice.index_usize asks i
    let («class», _) ← firm.sweep.class ring
    let i1 ← Array.index_usize next «class»
    let at1 ← alloc.vec.Vec.push «at» i1
    let i2 ← firm.sweep.row e ring count («class» < 3#usize)
    let i3 ← Array.index_usize next «class»
    let i4 ← i3 + i2
    let a ← Array.update next «class» i4
    ok (cont (iter1, a, at1))

/-- [seed_engine::firm::probe::placed]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.placed_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (asks : Slice (program.Ring × Std.Usize)) (next : Array Std.Usize 5#usize)
  («at» : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (Array Std.Usize 5#usize))
  := do
  loop
    (fun (iter1, next1, at1) => firm.probe.placed_loop.body e asks iter1 next1
      at1)
    (iter, next, «at»)

/-- [seed_engine::firm::probe::placed]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.placed
  (e : small.Small) (asks : Slice (program.Ring × Std.Usize)) :
  Result ((alloc.vec.Vec Std.Usize) × (Array Std.Usize 5#usize))
  := do
  let next := Array.repeat 5#usize 0#usize
  let i := Slice.len asks
  firm.probe.placed_loop { start := 0#usize, «end» := i } e asks next
    (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::firm::probe::fresh]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.fresh_loop.body
  (asks : Slice (program.Ring × Std.Usize)) (e : small.Small)
  («at» : alloc.vec.Vec Std.Usize) (number : Array Std.Usize 5#usize)
  (drawn : alloc.vec.Vec firm.sweep.Drawn)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref drawn
    let p ← Slice.index_usize asks i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «at» i
    let d ← firm.probe.vector e s number p i1
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::probe::fresh]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.fresh_loop
  (iter : core.ops.range.Range Std.Usize)
  (asks : Slice (program.Ring × Std.Usize)) (e : small.Small)
  («at» : alloc.vec.Vec Std.Usize) (number : Array Std.Usize 5#usize)
  (drawn : alloc.vec.Vec firm.sweep.Drawn) (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.probe.fresh_loop.body asks e «at» number drawn
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::probe::fresh]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.fresh
  (keys1 : keys.Keys) (label : Str) (name1 : Array Std.U8 64#usize)
  (family1 : program.Family) (asks : Slice (program.Ring × Std.Usize)) :
  Result (alloc.vec.Vec store.Data)
  := do
  let e ← keys.Terms.small keys1.terms
  let («at», next) ← firm.probe.placed e asks
  let p ← firm.probe.classes next family1
  let l ← firm.sweep.Logs.new e
  let t ← firm.sweep.Table.phi keys1 l 0#usize
  let (jobs, number) := p
  let a ← lanes.prefix (Rust.toStr "KMAC") label
  let s ← lift (Array.to_slice (Array.make 1#usize [ t ]))
  let s1 := alloc.vec.Vec.deref jobs
  let drawn ← firm.sweep.sweep keys1 (a, name1) 0#u32 s s1
  let i := Slice.len asks
  let out := alloc.vec.Vec.with_capacity store.Data i
  let i1 := Slice.len asks
  firm.probe.fresh_loop { start := 0#usize, «end» := i1 } asks e «at» number
    drawn out

/-- [seed_engine::firm::probe::veil]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.veil
  (keys1 : keys.Keys) (j : Std.Usize) (summary : Array Std.U8 64#usize)
  (rings : Slice program.Ring) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i ← lift (UScalar.cast .U8 j)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s1 ← lift (Array.to_slice summary)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let name1 ← hash.digest (Rust.toStr "seed-engine/firm-veil-name") s2
  let i1 ← 1#u32 <<< j
  let v ← firm.probe.ones rings
  let s3 := alloc.vec.Vec.deref v
  firm.probe.fresh keys1 (Rust.toStr "seed-engine/firm-veil") name1
    (program.Family.Known keys1.me i1) s3

/-- [seed_engine::firm::probe::masks]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.masks
  (keys1 : keys.Keys) (j : Std.Usize) (statement : Array Std.U8 64#usize)
  (asks : Slice (program.Ring × Std.Usize)) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i ← lift (UScalar.cast .U8 j)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s1 ← lift (Array.to_slice statement)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let name1 ← hash.digest (Rust.toStr "seed-engine/firm-acct-name") s2
  firm.probe.fresh keys1 (Rust.toStr "seed-engine/firm-acct") name1
    program.Family.All asks

/-- [seed_engine::firm::probe::nothing]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.nothing_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out store.Data.None
    ok (cont (iter1, out1))

/-- [seed_engine::firm::probe::nothing]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.nothing_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.probe.nothing_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::firm::probe::nothing]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.nothing
  (count : Std.Usize) : Result (alloc.vec.Vec store.Data) := do
  let out := alloc.vec.Vec.with_capacity store.Data count
  firm.probe.nothing_loop { start := 0#usize, «end» := count } out

/-- [seed_engine::firm::probe::set]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.set
  (store1 : store.Store) (w : program.Wire) (drawn : (store.Data × store.Data))
  :
  Result (store.Store × (store.Data × store.Data))
  := do
  let (d, d1) := drawn
  let b ← store.Data.is_some d
  if b
  then
    let (d2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points w
    let (d3, d4) := core.mem.swap d2 d
    let (d5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.values w
    let (d6, d7) := core.mem.swap d5 d1
    let v := index_mut_back d3
    let v1 := index_mut_back1 d6
    ok ({ store1 with points := v, values := v1 }, (d4, d7))
  else ok (store1, drawn)

/-- [seed_engine::firm::probe::whole]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.whole_loop.body
  (plan : program.Plan) (wanted : Slice program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × Std.Usize × Std.Usize))) (alloc.vec.Vec (program.Wire ×
    Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some i =>
    let w ← Slice.index_usize wanted i
    let w1 ← Slice.index_usize wanted i
    let i1 ← program.Plan.count plan w1
    let runs1 ← alloc.vec.Vec.push runs (w, 0#usize, i1)
    ok (cont (iter1, runs1))

/-- [seed_engine::firm::probe::whole]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.whole_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (wanted : Slice program.Wire)
  (runs : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, runs1) => firm.probe.whole_loop.body plan wanted iter1 runs1)
    (iter, runs)

/-- [seed_engine::firm::probe::whole]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.whole
  (plan : program.Plan) (wanted : Slice program.Wire) :
  Result (alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  := do
  let i := Slice.len wanted
  let runs :=
    alloc.vec.Vec.with_capacity (program.Wire × Std.Usize × Std.Usize) i
  let i1 := Slice.len wanted
  firm.probe.whole_loop { start := 0#usize, «end» := i1 } plan wanted runs

/-- [seed_engine::firm::probe::draw_once]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.draw_once
  (keys1 : keys.Keys) (small1 : program.Plan)
  (names : Slice (Array Std.U8 64#usize)) (k1 : Std.Usize) (left : Slice Bool)
  (store1 : store.Store) :
  Result store.Store
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      small1.regions k1
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      small1.regions k1
  let (name1, _) := r1.name
  let b ← Slice.index_usize left k1
  if b
  then
    let i := Slice.len left
    let a ← Slice.index_usize names name1
    draw.draw_among keys1 small1 r.stream (name1, 0#usize, i) a store1
  else ok store1

/-- [seed_engine::firm::probe::strike]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.strike_loop.body
  (regions : Slice program.Region) (stream : program.Use) (name1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (left : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some other =>
    let r ← Slice.index_usize regions other
    let r1 ← Slice.index_usize regions other
    let (i, _) := r1.name
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.ne program.Use.Insts.CoreCmpPartialEqUse
        core.cmp.PartialEqUsize (r.stream, i) (stream, name1)
    let b1 ← Slice.index_usize left other
    let s ← Slice.update left other (b1 && b)
    ok (cont (iter1, s))

/-- [seed_engine::firm::probe::strike]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.strike_loop
  (iter : core.ops.range.Range Std.Usize) (regions : Slice program.Region)
  (left : Slice Bool) (stream : program.Use) (name1 : Std.Usize) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, left1) => firm.probe.strike_loop.body regions stream name1
      iter1 left1)
    (iter, left)

/-- [seed_engine::firm::probe::strike]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.strike
  (regions : Slice program.Region) (k1 : Std.Usize) (left : Slice Bool) :
  Result (Slice Bool)
  := do
  let r ← Slice.index_usize regions k1
  let r1 ← Slice.index_usize regions k1
  let (name1, _) := r1.name
  let i := Slice.len left
  firm.probe.strike_loop { start := k1, «end» := i } regions left r.stream
    name1

/-- [seed_engine::firm::probe::draw_all]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.draw_all_loop.body
  (keys1 : keys.Keys) (small1 : program.Plan)
  (names : Slice (Array Std.U8 64#usize)) («from» : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (store.Data × store.Data)) (left : alloc.vec.Vec Bool)
  (points : alloc.vec.Vec store.Data) (values : alloc.vec.Vec store.Data)
  (v : alloc.vec.Vec store.Data) (v1 : alloc.vec.Vec store.Data)
  (v2 : alloc.vec.Vec ((program.Wire × program.Wire) × store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (store.Data ×
    store.Data)) × (alloc.vec.Vec Bool) × (alloc.vec.Vec store.Data) ×
    (alloc.vec.Vec store.Data) × (alloc.vec.Vec store.Data) × (alloc.vec.Vec
    store.Data) × (alloc.vec.Vec ((program.Wire × program.Wire) × store.Data)))
    (Slice (store.Data × store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let s := alloc.vec.Vec.deref left
    let store1 ←
      firm.probe.draw_once keys1 small1 names k1 s
        { points, values, publics := v, handed := v1, stars := v2 }
    let s1 := alloc.vec.Vec.deref small1.regions
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut left)
    let s3 ← firm.probe.strike s1 k1 s2
    let i ← Slice.index_usize «from» k1
    let ((d, d1), index_mut_back) ← Slice.index_mut_usize out i
    let (d2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points k1
    let (d3, d4) := core.mem.swap d d2
    let v3 := index_mut_back1 d4
    let left1 := deref_mut_back s3
    let s4 := index_mut_back (d3, d1)
    ok (cont (iter1, s4, left1, v3, store1.values, store1.publics,
      store1.handed, store1.stars))

/-- [seed_engine::firm::probe::draw_all]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.draw_all_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (small1 : program.Plan) (names : Slice (Array Std.U8 64#usize))
  («from» : Slice Std.Usize) (out : Slice (store.Data × store.Data))
  (left : alloc.vec.Vec Bool) (points : alloc.vec.Vec store.Data)
  (values : alloc.vec.Vec store.Data) (v : alloc.vec.Vec store.Data)
  (v1 : alloc.vec.Vec store.Data)
  (v2 : alloc.vec.Vec ((program.Wire × program.Wire) × store.Data)) :
  Result (Slice (store.Data × store.Data))
  := do
  loop
    (fun (iter1, out1, left1, points1, values1, v3, v4, v5) =>
      firm.probe.draw_all_loop.body keys1 small1 names «from» iter1 out1 left1
      points1 values1 v3 v4 v5)
    (iter, out, left, points, values, v, v1, v2)

/-- [seed_engine::firm::probe::draw_all]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.draw_all
  (keys1 : keys.Keys) (small1 : program.Plan)
  (names : Slice (Array Std.U8 64#usize)) («from» : Slice Std.Usize)
  (out : Slice (store.Data × store.Data)) :
  Result (Slice (store.Data × store.Data))
  := do
  let i := Slice.len «from»
  let points ← firm.probe.nothing i
  let i1 := Slice.len «from»
  let values ← firm.probe.nothing i1
  let i2 := Slice.len «from»
  let left ← alloc.vec.from_elem core.clone.CloneBool true i2
  let i3 := Slice.len «from»
  firm.probe.draw_all_loop { start := 0#usize, «end» := i3 } keys1 small1 names
    «from» out left points values (alloc.vec.Vec.new store.Data)
    (alloc.vec.Vec.new store.Data) (alloc.vec.Vec.new ((program.Wire ×
    program.Wire) × store.Data))

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Narrow}::add]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Narrow.add
  (self : firm.probe.Narrow) (node : program.Node)
  (p : (program.Region × Std.Usize)) (i : Std.Usize)
  (t : (program.Wire × Std.Usize × Std.Usize)) :
  Result firm.probe.Narrow
  := do
  let (region, «at») := p
  let (_, lane, count) := t
  let b ← program.Ring.whole node.ring
  let each ← if b
             then ok 256#usize
             else ok 1#usize
  let i1 ← each * lane
  let first ← «at» + i1
  let i2 ← program.Unit.bytes region.unit 1#usize
  let block ← 16#usize / i2
  let i3 ← first / block
  let start ← region.start + i3
  let i4 ← first % block
  let i5 ← each * count
  let len ← i4 + i5
  let i6 := alloc.vec.Vec.len self.regions
  let i7 ← first % block
  let n ← program.Node.Insts.CoreCloneClone.clone node
  let v ←
    alloc.vec.Vec.push self.nodes
      { n with count, op := (program.Op.Drawn i6 i7) }
  let v1 ←
    alloc.vec.Vec.push self.regions
      { region with also := 0#u32, copy := none, len, start }
  let v2 ← alloc.vec.Vec.push self.from i
  ok { regions := v1, nodes := v, «from» := v2 }

/-- [seed_engine::firm::probe::drawn_at]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.drawn_at
  (plan : program.Plan) (w : program.Wire) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes w
  match n.op with
  | program.Op.Drawn r «at» => ok (some (r, «at»))
  | program.Op.Second _ _ => ok none
  | program.Op.Low _ => ok none
  | program.Op.Sum _ _ => ok none
  | program.Op.Given => ok none
  | program.Op.OfSet _ => ok none
  | program.Op.Shown => ok none
  | program.Op.Xor _ _ => ok none
  | program.Op.Not _ => ok none
  | program.Op.And _ _ => ok none
  | program.Op.Flip _ _ => ok none
  | program.Op.Concat _ => ok none
  | program.Op.Pick _ _ => ok none
  | program.Op.Zero => ok none

/-- [seed_engine::firm::probe::number_at]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.number_at
  (plan : program.Plan) (w : program.Wire) :
  Result (Option (program.Region × Std.Usize))
  := do
  let o ← firm.probe.drawn_at plan w
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r, «at») := val
    let region ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions r
    let (u, b) ←
      match region.unit with
      | program.Unit.Word => ok (program.Unit.Word, false)
      | program.Unit.String => ok (program.Unit.String, false)
      | program.Unit.Number _ => ok (region.unit, true)
      | program.Unit.Up => ok (program.Unit.Up, false)
      | program.Unit.Prime => ok (program.Unit.Prime, false)
      | program.Unit.Down => ok (program.Unit.Down, false)
      | program.Unit.Small => ok (program.Unit.Small, false)
      | program.Unit.Short => ok (program.Unit.Short, false)
      | program.Unit.Large => ok (program.Unit.Large, false)
    if b
    then ok (some ({ region with unit := u }, «at»))
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (program.Region × Std.Usize) residual

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Narrow}::of]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.Narrow.of_loop.body
  (plan : program.Plan) (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (done1 : Slice Bool)
  (out : firm.probe.Narrow) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool) ×
    firm.probe.Narrow) (firm.probe.Narrow × (Slice Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, done1))
  | some i =>
    let (w, i1, i2) ← Slice.index_usize wanted i
    let o1 ← firm.probe.number_at plan w
    match o1 with
    | none => ok (cont (iter1, done1, out))
    | some «at» =>
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) plan.nodes w
      let out1 ← firm.probe.Narrow.add out n «at» i (w, i1, i2)
      let s ← Slice.update done1 i true
      ok (cont (iter1, s, out1))

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Narrow}::of]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.Narrow.of_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) (done1 : Slice Bool)
  (out : firm.probe.Narrow) :
  Result (firm.probe.Narrow × (Slice Bool))
  := do
  loop
    (fun (iter1, done2, out1) => firm.probe.Narrow.of_loop.body plan wanted
      iter1 done2 out1)
    (iter, done1, out)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Narrow}::of]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Narrow.of
  (plan : program.Plan) (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (done1 : Slice Bool) :
  Result (firm.probe.Narrow × (Slice Bool))
  := do
  let i := Slice.len wanted
  firm.probe.Narrow.of_loop { start := 0#usize, «end» := i } plan wanted done1
    {
      regions := (alloc.vec.Vec.new program.Region),
      nodes := (alloc.vec.Vec.new program.Node),
      «from» := (alloc.vec.Vec.new Std.Usize)
    }

/-- [seed_engine::firm::probe::numbers]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.numbers
  (keys1 : keys.Keys) (plan : program.Plan)
  (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (found : firm.probe.Found) :
  Result firm.probe.Found
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut found.done)
  let (narrow, s1) ← firm.probe.Narrow.of plan wanted s
  let b ← alloc.vec.Vec.is_empty Global narrow.from
  if b
  then let v := deref_mut_back s1
       ok { found with done := v }
  else
    let small1 ← program.Plan.Insts.CoreCloneClone.clone plan
    let s2 := alloc.vec.Vec.deref narrow.from
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut found.out)
    let s4 ←
      firm.probe.draw_all keys1
        {
          small1
            with
            nodes := narrow.nodes,
            steps := (alloc.vec.Vec.new program.Step),
            publics := (alloc.vec.Vec.new program.Shown),
            regions := narrow.regions
        } names s2 s3
    let v := deref_mut_back1 s4
    let v1 := deref_mut_back s1
    ok { out := v, done := v1 }

/-- [seed_engine::firm::probe::moved]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.moved_loop.body
  (x : Slice Std.U64) (skip : Std.Usize) (count : Std.Usize) (each : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← c + 1#usize
    let i2 ← i1 * w
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i, «end» := i2 }
    let i3 ← c * each
    let i4 ← c + 1#usize
    let i5 ← i4 * each
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i3, «end» := i5 }
    let s2 ← wire.copy_bits s 0#usize s1 skip count
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::probe::moved]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.moved_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (skip : Std.Usize) (count : Std.Usize) (each : Std.Usize) (w : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.probe.moved_loop.body x skip count each w iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::probe::moved]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.moved
  (x : Slice Std.U64) (m : Std.Usize) (skip : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  let each ← i / m
  let w ← core.num.Usize.div_ceil count 64#usize
  let i1 ← m * w
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  firm.probe.moved_loop { start := 0#usize, «end» := m } x skip count each w
    out

/-- [seed_engine::firm::probe::cut]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.cut
  (data : store.Data) (m : Std.Usize) (skip : Std.Usize) (count : Std.Usize) :
  Result store.Data
  := do
  if skip > 0#usize
  then
    let b : Bool ←
      match data with
      | store.Data.None => ok false
      | store.Data.Words _ => ok true
      | store.Data.Residues _ => ok false
      | store.Data.K _ => ok false
      | store.Data.F _ => ok false
      | store.Data.Wide _ => ok false
      | store.Data.L _ => ok false
      | store.Data.Six _ => ok false
      | store.Data.P _ => ok false
      | store.Data.Large _ => ok false
    if b
    then
      let s ← store.Data.words data
      let v ← firm.probe.moved s m skip count
      ok (store.Data.Words v)
    else ok data
  else ok data

/-- [seed_engine::firm::probe::before]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.before
  (ring : program.Ring) (lane : Std.Usize) : Result Std.Usize := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  if b
  then lane % 64#usize
  else ok 0#usize

/-- [seed_engine::firm::probe::put]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.put
  (e : small.Small) (drawn : firm.sweep.Drawn)
  (t : (program.Ring × Std.Usize × Std.Usize)) (own : Bool)
  («to» : (store.Data × store.Data)) :
  Result (store.Data × store.Data)
  := do
  let (ring, lane, count) := t
  let skip ← firm.probe.before ring lane
  let i ← skip + count
  let d ←
    firm.sweep.Drawn.take drawn e (ring, i, false) 0#usize (some
      firm.sweep.Units.ONE)
  let d1 ← firm.probe.cut d e.m skip count
  let (_, d2) := «to»
  if own
  then
    let i1 ← skip + count
    let d3 ← firm.sweep.Drawn.take drawn e (ring, i1, false) 0#usize none
    let d4 ← firm.probe.cut d3 1#usize skip count
    ok (d1, d4)
  else ok (d1, d2)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::take]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.Group.take_loop.body
  (v : alloc.vec.Vec firm.sweep.Job) (v1 : alloc.vec.Vec Std.Usize)
  (e : small.Small) (plan : program.Plan)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (drawn : Slice firm.sweep.Drawn) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (store.Data × store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (store.Data ×
    store.Data))) (Slice (store.Data × store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let «at» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        k1
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        firm.sweep.Job) v k1
    let (w, lane, count) ← Slice.index_usize wanted «at»
    let d ← Slice.index_usize drawn k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    let (p, index_mut_back) ← Slice.index_mut_usize out «at»
    let p1 ← firm.probe.put e d (n.ring, lane, count) j.own p
    let s := index_mut_back p1
    ok (cont (iter1, s))

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::take]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.Group.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec firm.sweep.Job)
  (v1 : alloc.vec.Vec Std.Usize) (e : small.Small) (plan : program.Plan)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (drawn : Slice firm.sweep.Drawn) (out : Slice (store.Data × store.Data)) :
  Result (Slice (store.Data × store.Data))
  := do
  loop
    (fun (iter1, out1) => firm.probe.Group.take_loop.body v v1 e plan wanted
      drawn iter1 out1)
    (iter, out)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::take]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Group.take
  (self : firm.probe.Group) (e : small.Small) (plan : program.Plan)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (drawn : Slice firm.sweep.Drawn) (out : Slice (store.Data × store.Data)) :
  Result (Slice (store.Data × store.Data))
  := do
  let i := alloc.vec.Vec.len self.jobs
  firm.probe.Group.take_loop { start := 0#usize, «end» := i } self.jobs
    self.from e plan wanted drawn out

/-- [seed_engine::firm::probe::place]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.place_loop.body
  (slots : Slice Std.Usize) (slot : Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← Slice.index_usize slots «at»
  if i != slot
  then let at1 ← «at» + 1#usize
       ok (cont at1)
  else ok (done «at»)

/-- [seed_engine::firm::probe::place]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.place_loop
  (slots : Slice Std.Usize) (slot : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => firm.probe.place_loop.body slots slot at1)
    «at»

/-- [seed_engine::firm::probe::place]:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[reducible]
def _root_.seed_engine.firm.probe.place
  (slots : Slice Std.Usize) (slot : Std.Usize) : Result Std.Usize := do
  firm.probe.place_loop slots slot 0#usize

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::table]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Group.table
  (self : firm.probe.Group) (keys1 : keys.Keys) (logs : firm.sweep.Logs)
  (slot : Std.Usize) :
  Result (Std.Usize × firm.probe.Group)
  := do
  let s := alloc.vec.Vec.deref self.slots
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s slot
  let (v, v1) ←
    if b
    then ok (self.slots, self.tables)
    else
      do
      let v2 ← alloc.vec.Vec.push self.slots slot
      let t ← firm.sweep.Table.phi keys1 logs slot
      let v3 ← alloc.vec.Vec.push self.tables t
      ok (v2, v3)
  let s1 := alloc.vec.Vec.deref v
  let i ← firm.probe.place s1 slot
  ok (i, { self with slots := v, tables := v1 })

/-- [seed_engine::firm::probe::owns]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.owns
  (family1 : program.Family) (me : Std.Usize) : Result Bool := do
  match family1 with
  | program.Family.All => ok false
  | program.Family.Known owner _ => ok (owner = me)
  | program.Family.One u =>
    let i ← u >>> me
    let i1 ← lift (i &&& 1#u32)
    ok (i1 = 0#u32)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::add]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Group.add
  (self : firm.probe.Group) (keys1 : keys.Keys) (logs : firm.sweep.Logs)
  (p : (program.Region × Std.Usize)) (ring : program.Ring) (i : Std.Usize)
  (run1 : (program.Wire × Std.Usize × Std.Usize)) :
  Result firm.probe.Group
  := do
  let (region, «at») := p
  let e ← keys.Terms.small keys1.terms
  let (table, self1) ← firm.probe.Group.table self keys1 logs region.slot
  let (_, i1, i2) := run1
  let skip ← firm.probe.before ring i1
  let (_, i3) ← firm.sweep.class ring
  let i4 ← i3 * region.start
  let i5 ← i4 + «at»
  let i6 ← i1 - skip
  let i7 ← firm.sweep.row e ring i6 false
  let at1 ← i5 + i7
  let i8 ← skip + i2
  let len ← firm.sweep.row e ring i8 false
  let own ← firm.probe.owns region.family keys1.me
  let (i9, _) ← firm.sweep.class ring
  let j ← firm.probe.job i9 len (region.family, own) table at1
  let v ← alloc.vec.Vec.push self1.jobs j
  let v1 ← alloc.vec.Vec.push self1.from i
  ok { self1 with jobs := v, «from» := v1 }

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::offer]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Group.offer
  (self : firm.probe.Group) (p : (keys.Keys × firm.sweep.Logs))
  (plan : program.Plan) (p1 : (program.Use × Std.Usize))
  (p2 : (Std.Usize × (program.Wire × Std.Usize × Std.Usize))) (done1 : Bool) :
  Result (Bool × firm.probe.Group)
  := do
  let (keys1, logs) := p
  let (stream, name1) := p1
  let (i, (w, i1, i2)) := p2
  let o ← firm.probe.drawn_at plan w
  match o with
  | none => ok (done1, self)
  | some p3 =>
    let (r, «at») := p3
    let region ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions r
    if done1
    then ok (true, self)
    else
      let b ← program.Use.Insts.CoreCmpPartialEqUse.eq region.stream stream
      if b
      then
        let (i3, _) := region.name
        if i3 = name1
        then
          let n ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Node) plan.nodes w
          let self1 ←
            firm.probe.Group.add self keys1 logs (region, «at») n.ring i (w,
              i1, i2)
          ok (true, self1)
        else ok (false, self)
      else ok (false, self)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::of]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.Group.of_loop.body
  (plan : program.Plan) (stream : (program.Use × Std.Usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) (keys1 : keys.Keys)
  (logs : firm.sweep.Logs) (iter : core.ops.range.Range Std.Usize)
  (done1 : Slice Bool) (out : firm.probe.Group) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool) ×
    firm.probe.Group) (firm.probe.Group × (Slice Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, done1))
  | some i =>
    let t ← Slice.index_usize wanted i
    let b ← Slice.index_usize done1 i
    let (b1, out1) ←
      firm.probe.Group.offer out (keys1, logs) plan stream (i, t) b
    let s ← Slice.update done1 i b1
    ok (cont (iter1, s, out1))

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::of]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.Group.of_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (stream : (program.Use × Std.Usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) (done1 : Slice Bool)
  (keys1 : keys.Keys) (logs : firm.sweep.Logs) (out : firm.probe.Group) :
  Result (firm.probe.Group × (Slice Bool))
  := do
  loop
    (fun (iter1, done2, out1) => firm.probe.Group.of_loop.body plan stream
      wanted keys1 logs iter1 done2 out1)
    (iter, done1, out)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Group}::of]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Group.of
  (p : (keys.Keys × firm.sweep.Logs)) (plan : program.Plan)
  (stream : (program.Use × Std.Usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) (first : Std.Usize)
  (done1 : Slice Bool) :
  Result (firm.probe.Group × (Slice Bool))
  := do
  let (keys1, logs) := p
  let i := Slice.len wanted
  firm.probe.Group.of_loop { start := first, «end» := i } plan stream wanted
    done1 keys1 logs
    {
      jobs := (alloc.vec.Vec.new firm.sweep.Job),
      «from» := (alloc.vec.Vec.new Std.Usize),
      slots := (alloc.vec.Vec.new Std.Usize),
      tables := (alloc.vec.Vec.new firm.sweep.Table)
    }

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Found}::group]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Found.group
  (self : firm.probe.Found) (p : (keys.Keys × firm.sweep.Logs))
  (plan : program.Plan) (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) (first : Std.Usize) :
  Result firm.probe.Found
  := do
  let (keys1, _) := p
  let (w, _, _) ← Slice.index_usize wanted first
  let o ← firm.probe.drawn_at plan w
  match o with
  | none => ok self
  | some p1 =>
    let (lead, _) := p1
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions lead
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions lead
    let (name1, _) := r1.name
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.done)
    let (group, s1) ←
      firm.probe.Group.of p plan (r.stream, name1) wanted first s
    let b ← alloc.vec.Vec.is_empty Global group.jobs
    if b
    then let v := deref_mut_back s1
         ok { self with done := v }
    else
      let a ← long.prefix r.stream
      let a1 ← Slice.index_usize names name1
      let s2 := alloc.vec.Vec.deref group.tables
      let s3 := alloc.vec.Vec.deref group.jobs
      let drawn ← firm.sweep.sweep keys1 (a, a1) 0#u32 s2 s3
      let s4 ← keys.Terms.small keys1.terms
      let s5 := alloc.vec.Vec.deref drawn
      let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.out)
      let s7 ← firm.probe.Group.take group s4 plan wanted s5 s6
      let v := deref_mut_back1 s7
      let v1 := deref_mut_back s1
      ok { out := v, done := v1 }

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Found}::groups]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.Found.groups_loop.body
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (plan : program.Plan) (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (logs : firm.sweep.Logs) (iter : core.ops.range.Range Std.Usize)
  (self : firm.probe.Found) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.probe.Found)
    firm.probe.Found)
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done self)
  | some first =>
    let self1 ←
      firm.probe.Found.group self
        ({
           terms := t,
           me := i,
           «name» := a,
           pairs := v,
           sets := v1,
           seeds := v2,
           crews := v3,
           covers := v4,
           tag := t1,
           origin := o,
           salt := a1,
           «seal» := o1
         }, logs) plan names wanted first
    ok (cont (iter1, self1))

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Found}::groups]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.Found.groups_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.probe.Found)
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (plan : program.Plan) (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (logs : firm.sweep.Logs) :
  Result firm.probe.Found
  := do
  loop
    (fun (iter1, self1) => firm.probe.Found.groups_loop.body t i a v v1 v2 v3
      v4 t1 o a1 o1 plan names wanted logs iter1 self1)
    (iter, self)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Found}::groups]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Found.groups
  (self : firm.probe.Found) (keys1 : keys.Keys) (plan : program.Plan)
  (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) :
  Result firm.probe.Found
  := do
  let s ← keys.Terms.small keys1.terms
  let logs ← firm.sweep.Logs.new s
  let i := Slice.len wanted
  firm.probe.Found.groups_loop { start := 0#usize, «end» := i } self
    keys1.terms keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds
    keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal plan
    names wanted logs

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Found}::new]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.Found.new_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (store.Data × store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (store.Data × store.Data))) (alloc.vec.Vec (store.Data × store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out (store.Data.None, store.Data.None)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Found}::new]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.Found.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (store.Data × store.Data)) :
  Result (alloc.vec.Vec (store.Data × store.Data))
  := do
  loop
    (fun (iter1, out1) => firm.probe.Found.new_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::firm::probe::{seed_engine::firm::probe::Found}::new]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.Found.new (count : Std.Usize) : Result firm.probe.Found := do
  let out := alloc.vec.Vec.with_capacity (store.Data × store.Data) count
  let out1 ← firm.probe.Found.new_loop { start := 0#usize, «end» := count } out
  let v ← alloc.vec.from_elem core.clone.CloneBool false count
  ok { out := out1, done := v }

/-- [seed_engine::firm::probe::lanes]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.lanes
  (keys1 : keys.Keys) (plan : program.Plan)
  (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (store.Data × store.Data))
  := do
  let i := Slice.len wanted
  let found ← firm.probe.Found.new i
  let found1 ← firm.probe.numbers keys1 plan names wanted found
  let found2 ← firm.probe.Found.groups found1 keys1 plan names wanted
  ok found2.out

/-- [seed_engine::firm::probe::wires]: loop body 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.probe.wires_loop.body
  (wanted : Slice program.Wire) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (drawn : alloc.vec.Vec (store.Data × store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    (alloc.vec.Vec (store.Data × store.Data))) store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some i =>
    let w ← Slice.index_usize wanted i
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (store.Data × store.Data)) drawn i
    let (store2, p1) ← firm.probe.set store1 w p
    let drawn1 := index_mut_back p1
    ok (cont (iter1, store2, drawn1))

/-- [seed_engine::firm::probe::wires]: loop 0:
    Source: 'seed-engine/src/firm/probe.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.probe.wires_loop
  (iter : core.ops.range.Range Std.Usize) (wanted : Slice program.Wire)
  (store1 : store.Store) (drawn : alloc.vec.Vec (store.Data × store.Data)) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2, drawn1) => firm.probe.wires_loop.body wanted iter1
      store2 drawn1)
    (iter, store1, drawn)

/-- [seed_engine::firm::probe::wires]:
    Source: 'seed-engine/src/firm/probe.rs' -/
def _root_.seed_engine.firm.probe.wires
  (keys1 : keys.Keys) (plan : program.Plan)
  (names : Slice (Array Std.U8 64#usize)) (wanted : Slice program.Wire)
  (store1 : store.Store) :
  Result store.Store
  := do
  let v ← firm.probe.whole plan wanted
  let s := alloc.vec.Vec.deref v
  let drawn ← firm.probe.lanes keys1 plan names s
  let i := Slice.len wanted
  firm.probe.wires_loop { start := 0#usize, «end» := i } wanted store1 drawn

end seed_engine
