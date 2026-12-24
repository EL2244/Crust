-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRelay.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::relay::sealed::append]: loop body 0:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.sealed.append_loop.body
  (sums : Slice (Option (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some j =>
    let o1 ← Slice.index_usize sums j
    match o1 with
    | none => ok (cont (iter1, replies))
    | some sum =>
      let (v, index_mut_back) ← Slice.index_mut_usize replies j
      let s ← lift (Array.to_slice sum)
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      let s1 := index_mut_back v1
      ok (cont (iter1, s1))

/-- [seed_engine::relay::sealed::append]: loop 0:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.sealed.append_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Option (Array Std.U8 32#usize)))
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => relay.sealed.append_loop.body sums iter1
      replies1)
    (iter, replies)

/-- [seed_engine::relay::sealed::append]:
    Source: 'seed-engine/src/relay/sealed.rs' -/
def _root_.seed_engine.relay.sealed.append
  (sums : Slice (Option (Array Std.U8 32#usize)))
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len sums
  relay.sealed.append_loop { start := 0#usize, «end» := i } sums replies

/-- [seed_engine::relay::sealed::{seed_engine::relay::Relay}::unseal]: loop body 1:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.sealed.Relay.unseal_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) («at» : Std.Usize)
  («to» : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some k1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» k1
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) tags i1
    let v1 ← Slice.index_usize messages i
    let i2 ← 32#usize * k1
    let i3 ← «at» + i2
    let i4 ← k1 + 1#usize
    let i5 ← 32#usize * i4
    let i6 ← «at» + i5
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i3, «end» := i6 }
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let tags1 := index_mut_back v2
    ok (cont (iter1, tags1))

/-- [seed_engine::relay::sealed::{seed_engine::relay::Relay}::unseal]: loop 1:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.sealed.Relay.unseal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (tags : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  («at» : Std.Usize) («to» : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, tags1) => relay.sealed.Relay.unseal_loop0_loop0.body messages
      i «at» «to» iter1 tags1)
    (iter, tags)

/-- [seed_engine::relay::sealed::{seed_engine::relay::Relay}::unseal]: loop body 0:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.sealed.Relay.unseal_loop0.body
  (self : relay.Relay) (p : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (tags : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, tags))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let v1 ← Slice.index_usize messages i
    let len := alloc.vec.Vec.len v1
    let i1 ← program.sealed.Plan.tags_sent p self.next l
    let «at» ← len - i1
    let i2 ← 1#u32 <<< l
    let i3 ← lift (~~~ i2)
    let i4 ← lift (all &&& i3)
    let «to» ← program.members i4
    let i5 ← len - «at»
    let i6 ← i5 / 32#usize
    let tags1 ←
      relay.sealed.Relay.unseal_loop0_loop0 { start := 0#usize, «end» := i6 }
        messages tags i «at» «to»
    let v2 ← Slice.index_usize messages i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v2 { «end» := «at» }
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v3
    ok (cont (iter1, out1, tags1))

/-- [seed_engine::relay::sealed::{seed_engine::relay::Relay}::unseal]: loop 0:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.sealed.Relay.unseal_loop0
  (self : relay.Relay) (iter : core.ops.range.Range Std.Usize)
  (p : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : Std.U32)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (tags : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1, tags1) => relay.sealed.Relay.unseal_loop0.body self p v
      messages all iter1 out1 tags1)
    (iter, out, tags)

/-- [seed_engine::relay::sealed::{seed_engine::relay::Relay}::unseal]: loop body 2:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.sealed.Relay.unseal_loop1.body
  (self : relay.Relay) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (guards : Std.U32) (all : Std.U32)
  (lists : Std.U32) (tags : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec (Option (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Option (Array Std.U8 32#usize))))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Option (Array
    Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums))
  | some i =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i1 ← all >>> j
    let i2 ← lift (i1 &&& 1#u32)
    let (b1, out1, iter2) ←
      if i2 = 1#u32
      then
        do
        let read ←
          if b
          then ok 0#usize
          else
            do
            let v1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) tags j
            ok (alloc.vec.Vec.len v1)
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) tags j
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) v1 { «end» := read }
        let (v2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) out i
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
        let s2 ← sealed.add_stream guards self.next a j s s1
        let v3 := deref_mut_back s2
        let out2 := index_mut_back v3
        ok (b, out2, iter1)
      else ok (b, out, iter1)
    let i3 ← lists >>> j
    let i4 ← lift (i3 &&& 1#u32)
    if i4 = 1#u32
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) tags j
      let s := alloc.vec.Vec.deref v1
      let a1 ← sealed.sum s
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          (Array Std.U8 32#usize))) sums i
      let sums1 := index_mut_back (some a1)
      ok (cont (iter2, b1, out1, sums1))
    else ok (cont (iter2, b1, out1, sums))

/-- [seed_engine::relay::sealed::{seed_engine::relay::Relay}::unseal]: loop 2:
    Source: 'seed-engine/src/relay/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.sealed.Relay.unseal_loop1
  (self : relay.Relay) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize) (b : Bool)
  (guards : Std.U32) (all : Std.U32) (lists : Std.U32)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (tags : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec (Option (Array Std.U8 32#usize))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Option
    (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, b1, out1, sums1) => relay.sealed.Relay.unseal_loop1.body self
      v a guards all lists tags iter1 b1 out1 sums1)
    (iter, b, out, sums)

/-- [seed_engine::relay::sealed::{seed_engine::relay::Relay}::unseal]:
    Source: 'seed-engine/src/relay/sealed.rs' -/
def _root_.seed_engine.relay.sealed.Relay.unseal
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Option
    (Array Std.U8 32#usize))))
  := do
  let t := alloc.vec.Vec.len self.targets
  let guards ← program.sealed.Plan.guards self.plan
  if guards = 0#u32
  then
    let v ←
      alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
        (core.clone.CloneArray 32#usize core.clone.CloneU8)) none t
    ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8), v)
  else
    let (all, lists) ← program.sealed.Plan.sealers self.plan self.next
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
    let tags ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) 32#usize
    let sums ←
      alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
        (core.clone.CloneArray 32#usize core.clone.CloneU8)) none t
    let (out1, tags1) ←
      relay.sealed.Relay.unseal_loop0 self { start := 0#usize, «end» := t }
        self.plan self.targets messages all out tags
    relay.sealed.Relay.unseal_loop1 self { start := 0#usize, «end» := t }
      self.targets self.g self.bare guards all lists out1 tags1 sums

end seed_engine
