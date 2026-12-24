-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.FirmAccountForms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::sides::own]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.own
  (all : alloc.vec.Vec store.Data) (of : Std.Usize) (j : Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec store.Data))
  := do
  if of = j
  then core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault store.Data) all
  else ok (out, all)

/-- [seed_engine::firm::account::sides::leave]: loop body 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sides.leave_loop.body
  (name1 : Slice Std.U8) (list : Slice Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (into : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (all : Slice (alloc.vec.Vec store.Data))
  (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec store.Data))) × (Slice
    (alloc.vec.Vec store.Data)) × (alloc.vec.Vec store.Data)) ((alloc.vec.Vec
    store.Data) × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize ×
    (alloc.vec.Vec store.Data))) × (Slice (alloc.vec.Vec store.Data))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, into, all))
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize all i
    let i1 ← Slice.index_usize list i
    let (out1, v1) ← firm.account.sides.own v i1 j out
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 name1
    let i2 ← Slice.index_usize list i
    let all1 := index_mut_back v1
    let (v3, index_mut_back1) ← Slice.index_mut_usize all1 i
    let (v4, v5) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault store.Data) v3
    let into1 ← alloc.vec.Vec.push into (v2, i2, v4)
    let s := index_mut_back1 v5
    ok (cont (iter1, into1, s, out1))

/-- [seed_engine::firm::account::sides::leave]: loop 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sides.leave_loop
  (iter : core.ops.range.Range Std.Usize)
  (into : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) (list : Slice Std.Usize)
  (all : Slice (alloc.vec.Vec store.Data)) (j : Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    Std.Usize × (alloc.vec.Vec store.Data))) × (Slice (alloc.vec.Vec
    store.Data)))
  := do
  loop
    (fun (iter1, into1, all1, out1) => firm.account.sides.leave_loop.body name1
      list j iter1 into1 all1 out1)
    (iter, into, all, out)

/-- [seed_engine::firm::account::sides::leave]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.leave
  (into : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) (list : Slice Std.Usize)
  (all : Slice (alloc.vec.Vec store.Data)) (j : Std.Usize) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    Std.Usize × (alloc.vec.Vec store.Data))) × (Slice (alloc.vec.Vec
    store.Data)))
  := do
  let i := Slice.len list
  firm.account.sides.leave_loop { start := 0#usize, «end» := i } into name1
    list all j (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::account::sides::seen]: loop body 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sides.seen_loop.body
  (all : Slice ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, _, _) ← Slice.index_usize all i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s name1
    ok (cont (iter1, out || b))

/-- [seed_engine::firm::account::sides::seen]: loop 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sides.seen_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => firm.account.sides.seen_loop.body all name1 iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::sides::seen]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.seen
  (all : Slice ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len all
  firm.account.sides.seen_loop { start := 0#usize, «end» := i } all name1 false

/-- [seed_engine::firm::account::sides::waits]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.waits
  (entry : ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec store.Data)))
  (name1 : Slice Std.U8) (j : Std.Usize) :
  Result Bool
  := do
  let (v, i, v1) := entry
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s name1
  if b
  then
    if i = j
    then let b1 ← alloc.vec.Vec.is_empty Global v1
         ok (¬ b1)
    else ok false
  else ok false

/-- [seed_engine::firm::account::sides::waiting]: loop body 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sides.waiting_loop.body
  (all : Slice ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let t ← Slice.index_usize all i
    let b ← firm.account.sides.waits t name1 j
    if b
    then ok (done o)
    else ok (cont iter1)

/-- [seed_engine::firm::account::sides::waiting]: loop 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sides.waiting_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) (j : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.account.sides.waiting_loop.body all name1 j iter1)
    iter

/-- [seed_engine::firm::account::sides::waiting]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.waiting
  (all : Slice ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (name1 : Slice Std.U8) (j : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len all
  firm.account.sides.waiting_loop { start := 0#usize, «end» := i } all name1 j

/-- [seed_engine::firm::account::sides::title]: loop body 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sides.title_loop.body
  (ask : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize ask i
    let i1 ← lift (UScalar.cast_fromBool .U8 b)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::sides::title]: loop 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sides.title_loop
  (iter : core.ops.range.Range Std.Usize) (ask : Slice Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.account.sides.title_loop.body ask iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::sides::title]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.title
  (r : Std.Usize) (label : Array Std.U8 64#usize) (ask : Slice Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len ask
  let i1 ← 68#usize + i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← lift (UScalar.cast .U32 r)
  let a ← lift (core.num.U32.to_le_bytes i2)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice label)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i3 := Slice.len ask
  firm.account.sides.title_loop { start := 0#usize, «end» := i3 } ask out2

/-- [seed_engine::firm::account::sides::drawn]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.drawn
  (mirror : firm.mirror.Mirror) (keys1 : keys.Keys)
  (p : (Std.Usize × (Array Std.U8 64#usize)))
  (p1 : ((Slice firm.words.Ask) × (Slice Bool))) (j : Std.Usize) :
  Result ((alloc.vec.Vec store.Data) × firm.mirror.Mirror)
  := do
  let (r, label) := p
  let (asks, ask) := p1
  let name1 ← firm.account.sides.title r label ask
  let s := alloc.vec.Vec.deref mirror.words
  let s1 := alloc.vec.Vec.deref name1
  let o ← firm.account.sides.waiting s s1 j
  match o with
  | none =>
    let s2 := alloc.vec.Vec.deref mirror.words
    let s3 := alloc.vec.Vec.deref name1
    let b ← firm.account.sides.seen s2 s3
    if b
    then
      let v ←
        firm.words.words keys1 label mirror.plan.parties.preparers asks ask j
      ok (v, mirror)
    else
      let i ← mirror.provers >>> j
      let i1 ← lift (i &&& 1#u32)
      if i1 = 0#u32
      then
        let v ←
          firm.words.words keys1 label mirror.plan.parties.preparers asks ask j
        ok (v, mirror)
      else
        let all ←
          firm.words.of_all keys1 label mirror.plan.parties.preparers asks ask
            mirror.provers
        let s4 := alloc.vec.Vec.deref name1
        let v ← program.members mirror.provers
        let s5 := alloc.vec.Vec.deref v
        let (s6, _) ← lift (alloc.vec.Vec.deref_mut all)
        let (v1, v2, _) ← firm.account.sides.leave mirror.words s4 s5 s6 j
        ok (v1, { mirror with words := v2 })
  | some i =>
    let ((v, i1, v1), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec store.Data)))
        mirror.words i
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault store.Data) v1
    let v4 := index_mut_back (v, i1, v3)
    ok (v2, { mirror with words := v4 })

/-- [seed_engine::firm::account::sides::asked]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.asked
  (keys1 : Option keys.Keys) (mirror : firm.mirror.Mirror)
  (views : Slice (Array Std.U8 64#usize)) (p : (Std.Usize × Std.Usize))
  (p1 : ((Slice firm.words.Ask) × (Slice Bool))) :
  Result ((alloc.vec.Vec store.Data) × firm.mirror.Mirror)
  := do
  let (_, ask) := p1
  let (r, j) := p
  let b ← core.slice.Slice.contains core.cmp.PartialEqBool ask true
  match keys1 with
  | none => ok (alloc.vec.Vec.new store.Data, mirror)
  | some keys2 =>
    if b
    then
      let a ← Slice.index_usize views 0#usize
      let i ← r - 1#usize
      let a1 ← Slice.index_usize views i
      let a2 ← firm.words.label a r a1
      firm.account.sides.drawn mirror keys2 (r, a2) p1 j
    else ok (alloc.vec.Vec.new store.Data, mirror)

/-- [seed_engine::firm::account::sides::end_words]: loop body 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sides.end_words_loop.body
  (terms1 : keys.Terms) (rings : Slice program.Ring) (online : Std.U32)
  (j : Std.Usize) (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Slice store.Data) (ends : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data) ×
    (alloc.vec.Vec store.Data)) ((Slice store.Data) × (alloc.vec.Vec
    store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, ends))
  | some i =>
    let i1 ← first + i
    let (d, index_mut_back) ← Slice.index_mut_usize words i1
    let (word, d1) := core.mem.replace d store.Data.None
    let r ← Slice.index_usize rings i
    let r1 ← Slice.index_usize rings i
    let d2 ← firm.tally.whole terms1 r1 1#usize word
    let d3 ← firm.account.forms.weighed terms1 r d2 online j
    let ends1 ← alloc.vec.Vec.push ends d3
    let s := index_mut_back d1
    ok (cont (iter1, s, ends1))

/-- [seed_engine::firm::account::sides::end_words]: loop 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sides.end_words_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (rings : Slice program.Ring) (online : Std.U32) (j : Std.Usize)
  (words : Slice store.Data) (first : Std.Usize)
  (ends : alloc.vec.Vec store.Data) :
  Result ((Slice store.Data) × (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, words1, ends1) => firm.account.sides.end_words_loop.body
      terms1 rings online j first iter1 words1 ends1)
    (iter, words, ends)

/-- [seed_engine::firm::account::sides::end_words]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.end_words
  (terms1 : keys.Terms) (rings : Slice program.Ring)
  (p : (Std.U32 × Std.Usize)) (words : Slice store.Data) (first : Std.Usize)
  (ends : alloc.vec.Vec store.Data) :
  Result ((Slice store.Data) × (alloc.vec.Vec store.Data))
  := do
  let (online, j) := p
  let i := Slice.len rings
  firm.account.sides.end_words_loop { start := 0#usize, «end» := i } terms1
    rings online j words first ends

/-- [seed_engine::firm::account::sides::negate]: loop body 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sides.negate_loop.body
  (rings : Slice program.Ring) (iter : core.ops.range.Range Std.Usize)
  (ends : Slice store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data))
    (Slice store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ends)
  | some i =>
    let r ← Slice.index_usize rings i
    let r1 ← Slice.index_usize rings i
    let d ← firm.mirror.zeros r1 1#usize 1#usize
    let d1 ← Slice.index_usize ends i
    let d2 ← firm.account.forms.minus r d d1
    let (d3, index_mut_back) ← Slice.index_mut_usize ends i
    let ends1 := index_mut_back d3
    let s ← Slice.update ends1 i d2
    ok (cont (iter1, s))

/-- [seed_engine::firm::account::sides::negate]: loop 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sides.negate_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (ends : Slice store.Data) :
  Result (Slice store.Data)
  := do
  loop
    (fun (iter1, ends1) => firm.account.sides.negate_loop.body rings iter1
      ends1)
    (iter, ends)

/-- [seed_engine::firm::account::sides::negate]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.negate
  (rings : Slice program.Ring) (ends : Slice store.Data) :
  Result (Slice store.Data)
  := do
  let i := Slice.len rings
  firm.account.sides.negate_loop { start := 0#usize, «end» := i } rings ends

/-- [seed_engine::firm::account::sides::linear_parts]: loop body 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sides.linear_parts_loop.body
  (flat : program.Plan) (store1 : store.Store) (i : Std.U32)
  (v : alloc.vec.Vec program.Wire) («class» : firm.pads.Class) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Data)
    store.Data)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let part ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        flat.nodes part
    let factor ← bundle.firm.weight flat.terms «class» i j n.slot
    let d ← store.Store.point store1 part
    let sum1 ← bundle.firm.add_scaled flat.terms «class» sum d factor
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::account::sides::linear_parts]: loop 0:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sides.linear_parts_loop
  (iter : core.ops.range.Range Std.Usize) (flat : program.Plan)
  (store1 : store.Store) (i : Std.U32) (v : alloc.vec.Vec program.Wire)
  («class» : firm.pads.Class) (j : Std.Usize) (sum : store.Data) :
  Result store.Data
  := do
  loop
    (fun (iter1, sum1) => firm.account.sides.linear_parts_loop.body flat store1
      i v «class» j iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::account::sides::linear_parts]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.linear_parts
  (flat : program.Plan) (store1 : store.Store) (step : program.Step)
  («class» : firm.pads.Class) (j : Std.Usize) (sum : store.Data) :
  Result store.Data
  := do
  let i := alloc.vec.Vec.len step.parts
  firm.account.sides.linear_parts_loop { start := 0#usize, «end» := i } flat
    store1 step.senders step.parts «class» j sum

/-- [seed_engine::firm::account::sides::linear_plain]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.linear_plain
  (flat : program.Plan) (store1 : store.Store) (step : program.Step)
  («class» : firm.pads.Class) (j : Std.Usize) (sum : store.Data) :
  Result store.Data
  := do
  let factor ← bundle.firm.weight flat.terms «class» step.senders j step.slot
  let d ← bundle.firm.part flat store1 step
  let sum1 ← bundle.firm.add_scaled flat.terms «class» sum d factor
  firm.account.sides.linear_parts flat store1 step «class» j sum1

/-- [seed_engine::firm::account::sides::linear]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.linear
  (flat : program.Plan) (store1 : store.Store) (load : program.firm.Load)
  (j : Std.Usize) (sum : store.Data) :
  Result store.Data
  := do
  match load.carry with
  | program.firm.Carry.Packed _ =>
    let d ← bundle.firm.term flat store1 load j
    bundle.firm.add_scaled flat.terms load.ask.class sum d 1#u32
  | program.firm.Carry.Plain «at» =>
    let b ←
      core.cmp.PartialEq.ne.trait_default
        firm.pads.Class.Insts.CoreCmpPartialEqClass load.ask.class
        firm.pads.Class.Bits
    if b
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) flat.steps «at»
      firm.account.sides.linear_plain flat store1 s load.ask.class j sum
    else
      let d ← bundle.firm.term flat store1 load j
      bundle.firm.add_scaled flat.terms load.ask.class sum d 1#u32
  | program.firm.Carry.Bare «at» =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        flat.steps «at»
    let d ← bundle.firm.part flat store1 s
    bundle.firm.add_scaled flat.terms load.ask.class sum d 1#u32
  | program.firm.Carry.List _ =>
    let d ← bundle.firm.term flat store1 load j
    bundle.firm.add_scaled flat.terms load.ask.class sum d 1#u32

/-- [seed_engine::firm::account::sides::word_weight]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.word_weight
  (terms1 : keys.Terms) (load : program.firm.Load) (j : Std.Usize) :
  Result Std.U32
  := do
  match load.carry with
  | program.firm.Carry.Packed _ => ok 1#u32
  | program.firm.Carry.Plain _ =>
    bundle.firm.weight terms1 load.ask.class load.senders j 0#usize
  | program.firm.Carry.Bare _ => ok 1#u32
  | program.firm.Carry.List _ => ok 1#u32

/-- [seed_engine::firm::account::sides::nought]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.nought
  (terms1 : keys.Terms) (load : program.firm.Load) : Result store.Data := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
      firm.pads.Class.Bits
  let small1 ← if b
               then ok program.Ring.Bit
               else ok load.ring
  let s ← keys.Terms.small terms1
  firm.mirror.zeros small1 load.ask.count s.m

/-- [seed_engine::firm::account::sides::worded]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.worded
  (terms1 : keys.Terms) (load : program.firm.Load) (lanes1 : Std.Usize)
  (j : Std.Usize) (words : Slice store.Data) :
  Result (store.Data × (Slice store.Data))
  := do
  match load.word with
  | none => let sum ← firm.account.sides.nought terms1 load
            ok (sum, words)
  | some w =>
    let (d, index_mut_back) ← Slice.index_mut_usize words w
    let (word, d1) := core.mem.replace d store.Data.None
    let b ← program.Ring.whole load.ring
    if b
    then
      let d2 ← firm.tally.whole terms1 load.ring lanes1 word
      let sum ← firm.account.forms.weighed terms1 load.ring d2 load.senders j
      let words1 := index_mut_back d1
      ok (sum, words1)
    else
      match load.ring with
      | program.Ring.Bit =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.Residue =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.K =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.F =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.Z _ => let words1 := index_mut_back d1
                            ok (word, words1)
      | program.Ring.L _ =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.P =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.Six =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.Short =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.P26 =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.Large =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)
      | program.Ring.Large6 =>
        let sum ← firm.account.sides.nought terms1 load
        let i ← firm.account.sides.word_weight terms1 load j
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum word i
        let words1 := index_mut_back d1
        ok (sum1, words1)

/-- [seed_engine::firm::account::sides::less]:
    Source: 'seed-engine/src/firm/account/sides.rs' -/
def _root_.seed_engine.firm.account.sides.less
  (terms1 : keys.Terms) (load : program.firm.Load) (lanes1 : Std.Usize)
  (b : Slice Std.U8) :
  Result (core.result.Result store.Data Abort)
  := do
  let b1 ← program.Ring.whole load.ring
  if b1
  then
    let d ← firm.mirror.zeros load.ring lanes1 1#usize
    let r ← store.Data.decode load.ring lanes1 b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let d1 ← firm.account.forms.minus load.ring d val
      ok (core.result.Result.Ok d1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Data (core.convert.FromSame Abort) residual
  else
    let sum ← firm.account.sides.nought terms1 load
    match load.ring with
    | program.Ring.Bit =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Residue =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.K =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.F =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Z _ =>
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let d ← firm.account.forms.minus load.ring sum val
        ok (core.result.Result.Ok d)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.L _ =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.P =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Six =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Short =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.P26 =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Large =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Large6 =>
      let i ← mldsa.ring.Q - 1#u32
      let i1 ← fp.MOD - 1#u32
      let i2 := read_discriminant load.ask.class
      let i3 ← lift (IScalar.hcast .Usize i2)
      let less ← Array.index_usize (Array.make 3#usize [ 1#u32, i, i1 ]) i3
      let r ← bundle.firm.take terms1 load b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum val less
        ok (core.result.Result.Ok sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual

end seed_engine
