-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelped.Types
import Rust.PingoHelped.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [pingo::engine::{pingo::engine::Relay}::new]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.glaze_helped.pingo.engine.Relay.new
  (d : pingo.params.Derived) (pid : Array Std.U8 64#usize)
  (layout : pingo.engine.Layout) :
  Result pingo.engine.Relay
  := do
  ok
    {
      row := d.row,
      layout,
      round := 1#usize,
      g := pid,
      shown := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    }

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop body 3:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop0_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize) (m : Std.Usize)
  (v : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some i =>
    let v1 ← Slice.index_usize messages j
    let i1 ← 32#usize * m
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i2
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) replies v
    let (i4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
        i
    let i5 ← lift (i4 ^^^ i3)
    let v3 := index_mut_back1 i5
    let replies1 := index_mut_back v3
    ok (cont (iter1, replies1))

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop 3:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (m : Std.Usize) (v : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) =>
      pingo.engine.Relay.impl.round_loop0_loop0_loop0_loop0.body messages j m v
      iter1 replies1)
    (iter, replies)

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop body 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some m =>
    let v ← if m < j
            then ok m
            else m + 1#usize
    let replies1 ←
      pingo.engine.Relay.impl.round_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 32#usize } messages replies j m v
    ok (cont (iter1, replies1))

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) =>
      pingo.engine.Relay.impl.round_loop0_loop0_loop0.body messages j iter1
      replies1)
    (iter, replies)

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop body 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop0.body
  (t : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some j =>
    let i ← t - 1#usize
    let replies1 ←
      pingo.engine.Relay.impl.round_loop0_loop0_loop0
        { start := 0#usize, «end» := i } messages replies j
    ok (cont (iter1, replies1))

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => pingo.engine.Relay.impl.round_loop0_loop0.body t
      messages iter1 replies1)
    (iter, replies)

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop body 5:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop1_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let v ← Slice.index_usize messages j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        sum i
    let i3 ← lift (i2 ^^^ i1)
    let sum1 := index_mut_back i3
    ok (cont (iter1, sum1))

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop 5:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (sum : alloc.vec.Vec Std.U8)
  (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sum1) => pingo.engine.Relay.impl.round_loop0_loop1_loop0.body
      messages j iter1 sum1)
    (iter, sum)

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop body 4:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop1.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i := alloc.vec.Vec.len sum
    let sum1 ←
      pingo.engine.Relay.impl.round_loop0_loop1_loop0
        { start := 0#usize, «end» := i } messages sum j
    ok (cont (iter1, sum1))

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop 4:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (sum : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sum1) => pingo.engine.Relay.impl.round_loop0_loop1.body
      messages iter1 sum1)
    (iter, sum)

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0.body
  (t : Std.Usize) (r : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (verdict : Std.Usize) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) ((core.result.Result
    pingo.engine.Replies pingo.Abort) × Std.Usize × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i ← r + 1#usize
    if r = verdict
    then
      let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 32#usize
      let replies ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v1
          t
      let replies1 ←
        pingo.engine.Relay.impl.round_loop0_loop0
          { start := 0#usize, «end» := t } t messages replies
      let s := alloc.vec.Vec.deref v
      let v2 ← pingo.engine.masked s count
      ok (done (core.result.Result.Ok (pingo.engine.Replies.Last replies1
        { masked := v2, digest := a }), i, a, v))
    else
      let i1 ← core.num.Usize.div_ceil bits 8#usize
      let sum ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
      let sum1 ←
        pingo.engine.Relay.impl.round_loop0_loop1
          { start := 0#usize, «end» := t } messages sum
      if pingo.engine.circuit.FIRST_OPEN <= r
      then
        if r <= pingo.engine.circuit.ROUNDS
        then
          let s := alloc.vec.Vec.deref sum1
          let i2 ← bits - count
          let v1 ← pingo.engine.small.take_bits s i2 count
          let v2 ← alloc.vec.Vec.push v v1
          let s1 := alloc.vec.Vec.deref sum1
          let (a1, _) ← pingo.engine.chain r a s1
          ok (done (core.result.Result.Ok (pingo.engine.Replies.All sum1), i,
            a1, v2))
        else
          let s := alloc.vec.Vec.deref sum1
          let (a1, _) ← pingo.engine.chain r a s
          ok (done (core.result.Result.Ok (pingo.engine.Replies.All sum1), i,
            a1, v))
      else
        let s := alloc.vec.Vec.deref sum1
        let (a1, _) ← pingo.engine.chain r a s
        ok (done (core.result.Result.Ok (pingo.engine.Replies.All sum1), i, a1,
          v))
  | some j =>
    let v1 ← Slice.index_usize messages j
    let s := alloc.vec.Vec.deref v1
    let b ← pingo.engine.fits s bits
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err pingo.Abort.Malformed, r, a, v))

/-- [pingo::engine::{pingo::engine::Relay}::round]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.glaze_helped.pingo.engine.Relay.impl.round_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (r : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (verdict : Std.Usize) (bits : Std.Usize) :
  Result ((core.result.Result pingo.engine.Replies pingo.Abort) × Std.Usize ×
    (Array Std.U8 64#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun iter1 => pingo.engine.Relay.impl.round_loop0.body t r a v messages
      count verdict bits iter1)
    iter

/-- [pingo::engine::{pingo::engine::Relay}::round]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.glaze_helped.pingo.engine.Relay.impl.round
  (self : pingo.engine.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result pingo.engine.Replies pingo.Abort) ×
    pingo.engine.Relay)
  := do
  let count ← pingo.engine.Layout.count self.layout
  let v ← pingo.engine.levels self.row self.layout
  let i := alloc.vec.Vec.len v
  let i1 ← pingo.engine.circuit.ROUNDS + i
  let verdict ← i1 + 2#usize
  let i2 := Slice.len messages
  if i2 != self.row.t
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    if self.round > verdict
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let bits ←
        if self.round = verdict
        then do
             let i3 ← self.row.t - 1#usize
             256#usize * i3
        else pingo.engine.message_bits self.row self.layout self.round
      let (r, i3, a, v1) ←
        pingo.engine.Relay.impl.round_loop0
          { start := 0#usize, «end» := self.row.t } self.row.t self.round
          self.g self.shown messages count verdict bits
      ok (r, { self with round := i3, g := a, shown := v1 })

end glaze_helped
