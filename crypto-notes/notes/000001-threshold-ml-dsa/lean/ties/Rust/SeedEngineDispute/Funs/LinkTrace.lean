-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::link::trace::put]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.put_loop.body
  (row : Array k.K 64#usize) (low : Slice k.K) (scale : k.K)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let k1 ← Array.index_usize row a
    let k2 ← Slice.index_usize low a
    let k3 ← k.K.times k1 k2
    let k4 ← k.K.times k3 scale
    let out1 ← alloc.vec.Vec.push out k4
    ok (cont (iter1, out1))

/-- [seed_engine::link::trace::put]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.put_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array k.K 64#usize)
  (low : Slice k.K) (scale : k.K) (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => link.trace.put_loop.body row low scale iter1 out1)
    (iter, out)

/-- [seed_engine::link::trace::put]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.put
  (row : Array k.K 64#usize) (low : Slice k.K) (scale : k.K) (left : Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  let i ← if left < link.powers.LANES
          then ok left
          else ok link.powers.LANES
  link.trace.put_loop { start := 0#usize, «end» := i } row low scale out

/-- [seed_engine::link::trace::put_all]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.put_all_loop.body
  (here : Slice Std.Usize) (count : Std.Usize) (word : Std.Usize)
  (chain : link.powers.Chain) (rows : Slice (Array k.K 64#usize))
  (low : Slice k.K) (high : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (program.Wire × (alloc.vec.Vec k.K))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (program.Wire
    × (alloc.vec.Vec k.K)))) (Slice (program.Wire × (alloc.vec.Vec k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← Slice.index_usize here k1
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) chain.rows i
    let row ← lift (core.option.Option.unwrap_or o1 0#usize)
    let i1 ← Slice.index_usize here k1
    let i2 ← core.num.Usize.div_ceil count link.powers.LANES
    let i3 ← i1 * i2
    let i4 ← i3 + word
    let scale ← Slice.index_usize high i4
    let a ← Slice.index_usize rows row
    let i5 ← link.powers.LANES * word
    let i6 ← count - i5
    let ((w, v), index_mut_back) ← Slice.index_mut_usize out k1
    let v1 ← link.trace.put a low scale i6 v
    let s := index_mut_back (w, v1)
    ok (cont (iter1, s))

/-- [seed_engine::link::trace::put_all]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.put_all_loop
  (iter : core.ops.range.Range Std.Usize) (here : Slice Std.Usize)
  (count : Std.Usize) (word : Std.Usize)
  (out : Slice (program.Wire × (alloc.vec.Vec k.K)))
  (chain : link.powers.Chain) (rows : Slice (Array k.K 64#usize))
  (low : Slice k.K) (high : Slice k.K) :
  Result (Slice (program.Wire × (alloc.vec.Vec k.K)))
  := do
  loop
    (fun (iter1, out1) => link.trace.put_all_loop.body here count word chain
      rows low high iter1 out1)
    (iter, out)

/-- [seed_engine::link::trace::put_all]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.put_all
  (p : (link.powers.Chain × (Slice (Array k.K 64#usize))))
  (here : Slice Std.Usize) (p1 : ((Slice k.K) × (Slice k.K)))
  (p2 : (Std.Usize × Std.Usize))
  (out : Slice (program.Wire × (alloc.vec.Vec k.K))) :
  Result (Slice (program.Wire × (alloc.vec.Vec k.K)))
  := do
  let (chain, rows) := p
  let (low, high) := p1
  let (count, word) := p2
  let i := Slice.len here
  link.trace.put_all_loop { start := 0#usize, «end» := i } here count word out
    chain rows low high

/-- [seed_engine::link::trace::room]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.room_loop.body
  (bits : Slice (program.Wire × Std.U32)) (here : Slice Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × (alloc.vec.Vec k.K)))) (alloc.vec.Vec (program.Wire ×
    (alloc.vec.Vec k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← Slice.index_usize here k1
    let (w, _) ← Slice.index_usize bits i
    let v := alloc.vec.Vec.with_capacity k.K count
    let out1 ← alloc.vec.Vec.push out (w, v)
    ok (cont (iter1, out1))

/-- [seed_engine::link::trace::room]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.room_loop
  (iter : core.ops.range.Range Std.Usize)
  (bits : Slice (program.Wire × Std.U32)) (here : Slice Std.Usize)
  (count : Std.Usize)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K)))
  := do
  loop
    (fun (iter1, out1) => link.trace.room_loop.body bits here count iter1 out1)
    (iter, out)

/-- [seed_engine::link::trace::room]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.room
  (bits : Slice (program.Wire × Std.U32)) (here : Slice Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K)))
  := do
  let i := Slice.len here
  link.trace.room_loop { start := 0#usize, «end» := i } bits here count
    (alloc.vec.Vec.new (program.Wire × (alloc.vec.Vec k.K)))

/-- [seed_engine::link::trace::in_slot]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.in_slot_loop.body
  (plan : program.Plan) (bits : Slice (program.Wire × Std.U32))
  (chain : link.powers.Chain) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (w, _) ← Slice.index_usize bits i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    if n.slot = slot
    then
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          Std.Usize)) chain.rows i
      let b := core.option.Option.is_some o1
      if b
      then let out1 ← alloc.vec.Vec.push out i
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::link::trace::in_slot]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.in_slot_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (bits : Slice (program.Wire × Std.U32)) (chain : link.powers.Chain)
  (slot : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => link.trace.in_slot_loop.body plan bits chain slot
      iter1 out1)
    (iter, out)

/-- [seed_engine::link::trace::in_slot]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.in_slot
  (plan : program.Plan) (bits : Slice (program.Wire × Std.U32))
  (chain : link.powers.Chain) (slot : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len bits
  link.trace.in_slot_loop { start := 0#usize, «end» := i } plan bits chain slot
    (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::numbers]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.Trace.numbers_loop.body
  (n : program.Numbers) (s : link.State) (i : Std.Usize) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (f : program.Factors)
  (i1 : Std.Usize) (low : Slice k.K) (high : Slice k.K)
  (chain : link.powers.Chain) (tables : link.powers.Tables)
  (here : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array k.K 64#usize))
  (base : Array (Array k.K 64#usize) 1#usize)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    k.K 64#usize)) × (Array (Array k.K 64#usize) 1#usize) × (alloc.vec.Vec
    (program.Wire × (alloc.vec.Vec k.K)))) (alloc.vec.Vec (program.Wire ×
    (alloc.vec.Vec k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some word =>
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut base)
    let s2 ←
      link.State.bases s
        { owner := i, count, bits := v, factors := f, modulus := i1 } tables
        word s1
    let base1 := to_slice_mut_back s2
    let a ← Array.index_usize base1 0#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array k.K
        64#usize)) rows 0#usize
    let rows1 := index_mut_back a
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows1)
    let s4 ← link.powers.Chain.run chain s3
    let rows2 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref rows2
    let s6 := alloc.vec.Vec.deref here
    let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out)
    let s8 ← link.trace.put_all (chain, s5) s6 (low, high) (n.count, word) s7
    let out1 := deref_mut_back1 s8
    ok (cont (iter1, rows2, base1, out1))

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::numbers]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.Trace.numbers_loop
  (n : program.Numbers) (iter : core.ops.range.Range Std.Usize)
  (s : link.State) (i : Std.Usize) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × Std.U32)) (f : program.Factors)
  (i1 : Std.Usize) (low : Slice k.K) (high : Slice k.K)
  (chain : link.powers.Chain) (tables : link.powers.Tables)
  (here : alloc.vec.Vec Std.Usize) (rows : alloc.vec.Vec (Array k.K 64#usize))
  (base : Array (Array k.K 64#usize) 1#usize)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K)))
  := do
  loop
    (fun (iter1, rows1, base1, out1) => link.trace.Trace.numbers_loop.body n s
      i count v f i1 low high chain tables here iter1 rows1 base1 out1)
    (iter, rows, base, out)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::numbers]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.Trace.numbers
  (self : link.trace.Trace) (plan : program.Plan) (n : program.Numbers)
  (slot : Std.Usize) (low : Slice k.K) (high : Slice k.K) :
  Result (alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K)))
  := do
  let v ← link.weights_of n
  let s := alloc.vec.Vec.deref v
  let chain ← link.powers.Chain.new s
  let tables ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      link.powers.Tables) self.powers.tables n.modulus
  let s1 := alloc.vec.Vec.deref n.bits
  let here ← link.trace.in_slot plan s1 chain slot
  let rows ← link.powers.Chain.room chain
  let a := Array.repeat 64#usize k.K.ZERO
  let s2 := alloc.vec.Vec.deref n.bits
  let s3 := alloc.vec.Vec.deref here
  let out ← link.trace.room s2 s3 n.count
  let b ← alloc.vec.Vec.is_empty Global here
  let i ←
    if b
    then ok 0#usize
    else core.num.Usize.div_ceil n.count link.powers.LANES
  link.trace.Trace.numbers_loop n { start := 0#usize, «end» := i } self.state
    n.owner n.count n.bits n.factors n.modulus low high chain tables here rows
    (Array.make 1#usize [ a ]) out

/-- [seed_engine::link::trace::layer]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.layer_loop.body
  (listed : Slice k.K) (u : Slice k.K) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (coins : link.tree.Coins)
  (factors : Slice k.K) (s : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.tree.Coins ×
    (Slice k.K) × (alloc.vec.Vec k.K)) ((alloc.vec.Vec k.K) × link.tree.Coins ×
    (Slice k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, coins, factors))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← «at» + i1
    let i3 ← 2#usize * i
    let i4 ← «at» + i3
    let i5 ← i4 + 2#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) listed { start := i2, «end» := i5 }
    let (coin, coins1) ← link.tree.Coins.next coins s1
    let k1 ← Slice.index_usize u i
    let k2 ← k.K.plus k1 coin
    let k3 ← Slice.index_usize u i
    let k4 ← k.K.square coin
    let k5 ← k.K.plus k3 k4
    let i6 ← 2#usize * i
    let i7 ← «at» + i6
    let factors1 ← Slice.update factors i7 k2
    let i8 ← 2#usize * i
    let i9 ← «at» + i8
    let i10 ← i9 + 1#usize
    let s2 ← Slice.update factors1 i10 k5
    let s3 ← alloc.vec.Vec.push s coin
    ok (cont (iter1, coins1, s2, s3))

/-- [seed_engine::link::trace::layer]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.layer_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice k.K)
  (coins : link.tree.Coins) (u : Slice k.K) («at» : Std.Usize)
  (factors : Slice k.K) (s : alloc.vec.Vec k.K) :
  Result ((alloc.vec.Vec k.K) × link.tree.Coins × (Slice k.K))
  := do
  loop
    (fun (iter1, coins1, factors1, s1) => link.trace.layer_loop.body listed u
      «at» iter1 coins1 factors1 s1)
    (iter, coins, factors, s)

/-- [seed_engine::link::trace::layer]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.layer
  (listed : Slice k.K) (coins : link.tree.Coins) (u : Slice k.K)
  («at» : Std.Usize) (factors : Slice k.K) :
  Result ((alloc.vec.Vec k.K) × link.tree.Coins × (Slice k.K))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ k.K.ZERO ] : Array k.K
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len u
  link.trace.layer_loop { start := 0#usize, «end» := i } listed coins u «at»
    factors ret

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::claims]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.Trace.claims_loop.body
  (listed : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (coins : link.tree.Coins) (v : alloc.vec.Vec k.K) (k1 : k.K)
  (out : alloc.vec.Vec ((alloc.vec.Vec k.K) × k.K)) (u : alloc.vec.Vec k.K)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.tree.Coins ×
    (alloc.vec.Vec k.K) × k.K × (alloc.vec.Vec ((alloc.vec.Vec k.K) × k.K)) ×
    (alloc.vec.Vec k.K) × Std.Usize) ((alloc.vec.Vec k.K) × k.K ×
    (alloc.vec.Vec ((alloc.vec.Vec k.K) × k.K)) × (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, k1, out, u))
  | some _ =>
    let s := alloc.vec.Vec.deref u
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let (s2, coins1, s3) ← link.trace.layer listed coins s «at» s1
    let i := alloc.vec.Vec.len u
    let i1 ← 2#usize * i
    let at1 ← «at» + i1
    let i2 ← at1 + 2#usize
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) listed { start := at1, «end» := i2 }
    let (k2, coins2) ← link.tree.Coins.next coins1 s4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) s2
        0#usize
    let v1 := deref_mut_back s3
    let out1 ← alloc.vec.Vec.push out (v1, k1)
    let i3 := Slice.len listed
    let v2 ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i3
    let s5 := index_mut_back k2
    let k3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) s5
        0#usize
    let k4 ← k.K.plus k3 k.K.ONE
    let k5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) s5
        0#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) v2
        at1
    let v3 := index_mut_back1 k4
    let i4 ← at1 + 1#usize
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) v3 i4
    let at2 ← at1 + 2#usize
    let v4 := index_mut_back2 k5
    ok (cont (iter1, coins2, v4, k.K.ZERO, out1, s5, at2))

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::claims]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.Trace.claims_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice k.K)
  (coins : link.tree.Coins) (v : alloc.vec.Vec k.K) (k1 : k.K)
  (out : alloc.vec.Vec ((alloc.vec.Vec k.K) × k.K)) (u : alloc.vec.Vec k.K)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec k.K) × k.K × (alloc.vec.Vec ((alloc.vec.Vec k.K) ×
    k.K)) × (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, coins1, v1, k2, out1, u1, at1) =>
      link.trace.Trace.claims_loop.body listed iter1 coins1 v1 k2 out1 u1 at1)
    (iter, coins, v, k1, out, u, «at»)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::claims]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.Trace.claims
  (self : link.trace.Trace) (plan : program.Plan) (d : program.Dealer)
  (store1 : store.Store) :
  Result ((alloc.vec.Vec ((alloc.vec.Vec k.K) × k.K)) × (alloc.vec.Vec k.K))
  := do
  let d1 ← link.reply plan store1 d.list
  let listed ← store.Data.k d1
  let coins ← link.State.coins self.state self.powers.g d.owner
  let i := Slice.len listed
  let v ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i
  let k1 ← link.State.root plan d self.powers store1
  let (v1, k2, out, u) ←
    link.trace.Trace.claims_loop { start := 0#usize, «end» := d.depth } listed
      coins v k1 (alloc.vec.Vec.new ((alloc.vec.Vec k.K) × k.K))
      (alloc.vec.Vec.new k.K) 0#usize
  let out1 ← alloc.vec.Vec.push out (v1, k2)
  ok (out1, u)

/-- [seed_engine::link::trace::fixed]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.fixed_loop.body
  (rows : Slice (Array k.K 64#usize)) (count : Std.Usize) (low : Slice k.K)
  (high : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some word =>
    let a ← Slice.index_usize rows word
    let k1 ← Slice.index_usize high word
    let i ← link.powers.LANES * word
    let i1 ← count - i
    let out1 ← link.trace.put a low k1 i1 out
    ok (cont (iter1, out1))

/-- [seed_engine::link::trace::fixed]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.fixed_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (Array k.K 64#usize))
  (count : Std.Usize) (low : Slice k.K) (high : Slice k.K)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => link.trace.fixed_loop.body rows count low high iter1
      out1)
    (iter, out)

/-- [seed_engine::link::trace::fixed]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.fixed
  (rows : Slice (Array k.K 64#usize)) (count : Std.Usize) (low : Slice k.K)
  (high : Slice k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  let i ← core.num.Usize.div_ceil count link.powers.LANES
  link.trace.fixed_loop { start := 0#usize, «end» := i } rows count low high
    (alloc.vec.Vec.new k.K)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::last]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.Trace.last_loop0.body
  (self : link.trace.Trace) (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (slot : Std.Usize) («at» : alloc.vec.Vec Std.Usize) (low : alloc.vec.Vec k.K)
  (high : alloc.vec.Vec k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × (alloc.vec.Vec k.K)))) (program.Plan × (alloc.vec.Vec
    (program.Wire × (alloc.vec.Vec k.K)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, out))
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) plan.numbers i
    let s := alloc.vec.Vec.deref low
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «at» l
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)
        high { start := i1 }
    let v1 ← link.trace.Trace.numbers self plan n slot s s1
    let (out1, _) ← alloc.vec.Vec.append Global out v1
    ok (cont (iter1, out1))

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::last]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.Trace.last_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.trace.Trace)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize) (slot : Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (low : alloc.vec.Vec k.K)
  (high : alloc.vec.Vec k.K)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (program.Plan × (alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))))
  := do
  loop
    (fun (iter1, out1) => link.trace.Trace.last_loop0.body self plan v slot
      «at» low high iter1 out1)
    (iter, out)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::last]: loop body 1:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.Trace.last_loop1.body
  (self : link.trace.Trace) (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (low : alloc.vec.Vec k.K) (high : alloc.vec.Vec k.K)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × (alloc.vec.Vec k.K)))) (alloc.vec.Vec (program.Wire ×
    (alloc.vec.Vec k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (_, i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)) self.powers.fixed i
    let (_, _, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let rows ← Array.index_usize a i1
    let i2 := alloc.vec.Vec.len v
    let i3 ← i2 + j
    let first ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «at» i3
    let (w, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let s := alloc.vec.Vec.deref rows
    let (w1, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) more j
    let i4 ← program.Plan.count plan w1
    let s1 := alloc.vec.Vec.deref low
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)
        high { start := first }
    let v1 ← link.trace.fixed s i4 s1 s2
    let out1 ← alloc.vec.Vec.push out (w, v1)
    ok (cont (iter1, out1))

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::last]: loop 1:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.Trace.last_loop1
  (iter : core.ops.range.Range Std.Usize) (self : link.trace.Trace)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.Usize)
  (more : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (low : alloc.vec.Vec k.K) (high : alloc.vec.Vec k.K)
  (out : alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) :
  Result (alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K)))
  := do
  loop
    (fun (iter1, out1) => link.trace.Trace.last_loop1.body self plan v «at»
      more low high iter1 out1)
    (iter, out)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::last]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.Trace.last
  (self : link.trace.Trace) (plan : program.Plan) (d : program.Dealer)
  (store1 : store.Store) (slot : Std.Usize) :
  Result ((alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) × k.K)
  := do
  let p ← link.trace.Trace.claims self plan d store1
  let «at» ← link.starts plan d
  let more ← link.added d
  let (claims, u) := p
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice k.K) u
      { «end» := 6#usize }
  let low ← link.powers.eq s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) u
      { start := 6#usize }
  let high ← link.powers.eq s1
  let i := alloc.vec.Vec.len d.numbers
  let (plan1, out) ←
    link.trace.Trace.last_loop0 { start := 0#usize, «end» := i } self plan
      d.numbers slot «at» low high (alloc.vec.Vec.new (program.Wire ×
      (alloc.vec.Vec k.K)))
  if slot > 0#usize
  then ok (out, k.K.ZERO)
  else
    let i1 := alloc.vec.Vec.len more
    let out1 ←
      link.trace.Trace.last_loop1 { start := 0#usize, «end» := i1 } self plan1
        d.numbers «at» more low high out
    let (c, _) ← alloc.vec.Vec.swap_remove Global claims d.depth
    let (_, w) ← link.wires plan1 d.list
    let (v, k1) := c
    let out2 ← alloc.vec.Vec.push out1 (w, v)
    let k2 ← k.K.plus k1 k.K.ONE
    ok (out2, k2)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::lane]: loop body 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.trace.Trace.lane_loop.body
  (self : link.trace.Trace) (plan : program.Plan) (store1 : store.Store)
  (w : program.Wire) (lane : Std.Usize)
  (dealers : alloc.vec.Vec program.Dealer)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option ((alloc.vec.Vec
    (program.Wire × (alloc.vec.Vec k.K))) × k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some p =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p
    let d1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) dealers p
    let (_, list) ← link.wires plan d1.list
    let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq w d.left
    if b
    then
      let i ← program.Plan.count plan list
      let factors ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i
      let i1 ← lane + 1#usize
      let i2 ← lane * i1
      let i3 ← 2#usize * lane
      let i4 ← i2 + i3
      let b1 ← program.Wire.Insts.CoreCmpPartialEqWire.eq w d.right
      let i5 ← lift (UScalar.cast_fromBool .Usize b1)
      let i6 ← i4 + i5
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K)
          factors i6
      let factors1 := index_mut_back k.K.ONE
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ (list, factors1) ] :
          Array (program.Wire × (alloc.vec.Vec k.K)) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (done (some (ret, k.K.ZERO)))
    else
      let b1 ← program.Wire.Insts.CoreCmpPartialEqWire.eq w d.right
      if b1
      then
        let i ← program.Plan.count plan list
        let factors ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i
        let i1 ← lane + 1#usize
        let i2 ← lane * i1
        let i3 ← 2#usize * lane
        let i4 ← i2 + i3
        let b2 ← program.Wire.Insts.CoreCmpPartialEqWire.eq w d.right
        let i5 ← lift (UScalar.cast_fromBool .Usize b2)
        let i6 ← i4 + i5
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K)
            factors i6
        let factors1 := index_mut_back k.K.ONE
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ (list, factors1) ] :
            Array (program.Wire × (alloc.vec.Vec k.K)) 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (done (some (ret, k.K.ZERO)))
      else
        let b2 ← program.Wire.Insts.CoreCmpPartialEqWire.eq w d.claims
        if b2
        then
          let (v, _) ← link.trace.Trace.claims self plan d store1
          let ((v1, k1), _) ← alloc.vec.Vec.swap_remove Global v lane
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ (list, v1) ] : Array
              (program.Wire × (alloc.vec.Vec k.K)) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          ok (done (some (ret, k1)))
        else
          let b3 ← program.Wire.Insts.CoreCmpPartialEqWire.eq w d.last
          if b3
          then
            let p1 ← link.trace.Trace.last self plan d store1 lane
            ok (done (some p1))
          else ok (cont iter1)

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::lane]: loop 0:
    Source: 'seed-engine/src/link/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.link.trace.Trace.lane_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.trace.Trace)
  (plan : program.Plan) (store1 : store.Store) (w : program.Wire)
  (lane : Std.Usize) (dealers : alloc.vec.Vec program.Dealer) :
  Result (Option ((alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) × k.K))
  := do
  loop
    (fun iter1 => link.trace.Trace.lane_loop.body self plan store1 w lane
      dealers iter1)
    iter

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::lane]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.Trace.lane
  (self : link.trace.Trace) (plan : program.Plan) (store1 : store.Store)
  (w : program.Wire) (lane : Std.Usize) :
  Result (Option ((alloc.vec.Vec (program.Wire × (alloc.vec.Vec k.K))) × k.K))
  := do
  let l ← link.link plan
  let i := alloc.vec.Vec.len l.dealers
  link.trace.Trace.lane_loop { start := 0#usize, «end» := i } self plan store1
    w lane l.dealers

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::new]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.Trace.new
  (plan : program.Plan) (rid : Array Std.U8 64#usize)
  (g : Array Std.U8 64#usize) (store1 : store.Store) (without : Std.U64) :
  Result link.trace.Trace
  := do
  let state ←
    link.State.weigh
      {
        weights := (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U32))),
        factors := (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U32))),
        without,
        powers := none
      } plan rid store1
  let p ← link.State.expand plan rid g store1
  ok { state, powers := p }

/-- [seed_engine::link::trace::{seed_engine::link::trace::Trace}::weights]:
    Source: 'seed-engine/src/link/trace.rs' -/
def _root_.seed_engine.link.trace.Trace.weights
  (self : link.trace.Trace) (tie : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (alloc.vec.Vec Std.U32))) self.state.weights tie
  ok (alloc.vec.Vec.deref v)

end seed_engine
