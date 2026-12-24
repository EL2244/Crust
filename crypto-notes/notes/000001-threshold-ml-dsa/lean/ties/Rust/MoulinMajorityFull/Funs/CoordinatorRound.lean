-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.PackedDeal
import Rust.MoulinMajorityFull.Funs.PackedGiven
import Rust.MoulinMajorityFull.Funs.PackedRoutes
import Rust.MoulinMajorityFull.Funs.PackedShape
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Coordinator
import Rust.MoulinMajorityFull.Types.CoordinatorInbound
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::new]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Gathered.new_loop0.body
  (v : alloc.vec.Vec wire.Vector) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector) v
        k
    let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 v1.count
    let sums1 ← alloc.vec.Vec.push sums v2
    ok (cont (iter1, sums1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::new]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Gathered.new_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Vector)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1) => coordinator.Gathered.new_loop0.body v iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::new]: loop body 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Gathered.new_loop1.body
  (v : alloc.vec.Vec wire.Vector) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector) v
        k
    let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 v1.count
    let sums1 ← alloc.vec.Vec.push sums v2
    ok (cont (iter1, sums1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::new]: loop 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Gathered.new_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Vector)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1) => coordinator.Gathered.new_loop1.body v iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::new]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Gathered.new
  (field1 : wire.Field) (own : alloc.vec.Vec Std.U8) (parties : Std.Usize) :
  Result coordinator.Gathered
  := do
  let r ← wire.Field.route field1
  match r with
  | wire.Route.Listed =>
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) parties
    ok (coordinator.Gathered.Entries v)
  | wire.Route.Summed =>
    let i := alloc.vec.Vec.len field1.entry
    let sums ←
      coordinator.Gathered.new_loop0 { start := 0#usize, «end» := i }
        field1.entry (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    ok (coordinator.Gathered.Sums sums)
  | wire.Route.Echo _ =>
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) parties
    ok (coordinator.Gathered.Entries v)
  | wire.Route.Direct =>
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) parties
    ok (coordinator.Gathered.Entries v)
  | wire.Route.Dealt =>
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) parties
    ok (coordinator.Gathered.Entries v)
  | wire.Route.Told =>
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) parties
    ok (coordinator.Gathered.Entries v)
  | wire.Route.Kept =>
    let i := alloc.vec.Vec.len field1.entry
    let sums ←
      coordinator.Gathered.new_loop1 { start := 0#usize, «end» := i }
        field1.entry (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    ok (coordinator.Gathered.Sums sums)
  | wire.Route.Added =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ own ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (coordinator.Gathered.Entries ret)
  | wire.Route.Spread _ =>
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) parties
    ok (coordinator.Gathered.Entries v)
  | wire.Route.Pack =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
    match p.deals with
    | none => ok coordinator.Gathered.Revealed
    | some deals =>
      let pd ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
      let d ← packed.deal.Decoded.room pd
      ok (coordinator.Gathered.Decoded d)
  | wire.Route.Give =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
    match p.gives with
    | none => ok coordinator.Gathered.Revealed
    | some gives =>
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global gives
      let p1 ←
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
      let s := alloc.vec.Vec.deref p1.reveals
      let v ← packed.given.unread g s
      ok (coordinator.Gathered.Read v own)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::new]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.new_loop0.body
  (fields : alloc.vec.Vec wire.Field) (quorum1 : alloc.sync.Arc quorum.Quorum)
  (iter : core.ops.range.Range Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (gathered : alloc.vec.Vec coordinator.Gathered) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec coordinator.Gathered))
    (alloc.vec.Vec coordinator.Gathered))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gathered)
  | some i =>
    let i1 := alloc.vec.Vec.len data
    let (data1, own) ←
      if i < i1
      then
        do
        let (v, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) data i
        let (own1, v1) := core.mem.replace v (alloc.vec.Vec.new Std.U8)
        let data2 := index_mut_back v1
        ok (data2, own1)
      else ok (data, alloc.vec.Vec.new Std.U8)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
    let i2 ← quorum.Quorum.len q
    let g ← coordinator.Gathered.new f own i2
    let gathered1 ← alloc.vec.Vec.push gathered g
    ok (cont (iter1, data1, gathered1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::new]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.new_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (quorum1 : alloc.sync.Arc quorum.Quorum)
  (gathered : alloc.vec.Vec coordinator.Gathered) :
  Result (alloc.vec.Vec coordinator.Gathered)
  := do
  loop
    (fun (iter1, data1, gathered1) => coordinator.Round.new_loop0.body fields
      quorum1 iter1 data1 gathered1)
    (iter, data, gathered)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::new]: loop body 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.new_loop1.body
  (senders : core.ops.range.Range Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done taken)
  | some place =>
    let taken1 ← alloc.vec.Vec.push taken (place < senders.start)
    ok (cont (iter1, taken1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::new]: loop 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (senders : core.ops.range.Range Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, taken1) => coordinator.Round.new_loop1.body senders iter1
      taken1)
    (iter, taken)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::new]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.new
  (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (quorum1 : alloc.sync.Arc quorum.Quorum) :
  Result coordinator.Round
  := do
  let i := alloc.vec.Vec.len fields
  let gathered ←
    coordinator.Round.new_loop0 { start := 0#usize, «end» := i } fields data
      quorum1 (alloc.vec.Vec.new coordinator.Gathered)
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
  let s := alloc.vec.Vec.deref fields
  let s1 ← wire.senders s
  let senders ← quorum.Quorum.places q s1
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
  let i1 ← quorum.Quorum.len q1
  let taken ←
    coordinator.Round.new_loop1 { start := 0#usize, «end» := i1 } senders
      (alloc.vec.Vec.new Bool)
  ok { fields, quorum := quorum1, gathered, taken }

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::owing]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.owing_loop.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (owing : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done owing)
  | some place =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v place
    if b
    then ok (cont (iter1, owing))
    else let owing1 ← alloc.vec.Vec.push owing place
         ok (cont (iter1, owing1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::owing]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.owing_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (owing : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, owing1) => coordinator.Round.owing_loop.body v iter1 owing1)
    (iter, owing)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::owing]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.owing
  (self : coordinator.Round) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.taken
  coordinator.Round.owing_loop { start := 0#usize, «end» := i } self.taken
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority_full::coordinator::add]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.add_loop.body
  (modulus : Std.U64) (values : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let i ← Slice.index_usize sums k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        values k
    let sum ← i + i1
    let sum1 ← if sum >= modulus
               then sum - modulus
               else ok sum
    let s ← Slice.update sums k sum1
    ok (cont (iter1, s))

/-- [moulin_majority_full::coordinator::add]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.add_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (modulus : Std.U64) (values : alloc.vec.Vec Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => coordinator.add_loop.body modulus values iter1
      sums1)
    (iter, sums)

/-- [moulin_majority_full::coordinator::add]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.add
  (sums : Slice Std.U64) (vector : wire.Vector) (bytes : Slice Std.U8) :
  Result (Slice Std.U64)
  := do
  let values ← wire.Vector.read_words vector bytes
  let i := alloc.vec.Vec.len values
  coordinator.add_loop { start := 0#usize, «end» := i } sums vector.modulus
    values

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::take]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Gathered.take_loop.body
  (bytes : Slice Std.U8) (entry : alloc.vec.Vec wire.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) sums k
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        entry k
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        entry k
    let i ← wire.Vector.len v2
    let i1 ← «at» + i
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := «at», «end» := i1 }
    let s2 ← coordinator.add s v1 s1
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        entry k
    let i2 ← wire.Vector.len v3
    let at1 ← «at» + i2
    let v4 := deref_mut_back s2
    let sums1 := index_mut_back v4
    ok (cont (iter1, sums1, at1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::take]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Gathered.take_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (entry : alloc.vec.Vec wire.Vector)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1, at1) => coordinator.Gathered.take_loop.body bytes entry
      iter1 sums1 at1)
    (iter, sums, «at»)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::take]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Gathered.take
  (self : coordinator.Gathered) (field1 : wire.Field) (place : Std.Usize)
  (bytes : Slice Std.U8) :
  Result coordinator.Gathered
  := do
  match self with
  | coordinator.Gathered.Entries entries =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) entries place
    let entries1 := index_mut_back v
    ok (coordinator.Gathered.Entries entries1)
  | coordinator.Gathered.Sums sums =>
    let i := alloc.vec.Vec.len field1.entry
    let sums1 ←
      coordinator.Gathered.take_loop { start := 0#usize, «end» := i } bytes
        field1.entry sums 0#usize
    ok (coordinator.Gathered.Sums sums1)
  | coordinator.Gathered.Revealed => ok coordinator.Gathered.Revealed
  | coordinator.Gathered.Read read v =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
    match p.gives with
    | none => ok self
    | some gives =>
      let i := alloc.vec.Vec.len read
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global gives
      let s ← packed.given.Gives.impl.shape g
      let i1 ← packed.shape.Shape.impl.k s
      let count ← i / i1
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global gives
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut read)
      let s2 ← packed.given.fold_entry g1 count place bytes s1
      let read1 := deref_mut_back s2
      ok (coordinator.Gathered.Read read1 v)
  | coordinator.Gathered.Decoded dealt1 =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
    match p.deals with
    | none => ok self
    | some deals =>
      let pd ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
      let dealt2 ← packed.deal.decode_entry pd place bytes dealt1
      ok (coordinator.Gathered.Decoded dealt2)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::take]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.take_loop0.body
  (v : alloc.vec.Vec wire.Field) (a : alloc.sync.Arc quorum.Quorum)
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec wire.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wire.Vector)) (alloc.vec.Vec wire.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let v1 ← wire.Field.sent_in f q place
    let s := alloc.vec.Vec.deref v1
    let form1 ←
      alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::take]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.take_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (a : alloc.sync.Arc quorum.Quorum) (place : Std.Usize)
  (form : alloc.vec.Vec wire.Vector) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  loop
    (fun (iter1, form1) => coordinator.Round.take_loop0.body v a place iter1
      form1)
    (iter, form)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::take]: loop body 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.take_loop1.body
  (v : alloc.vec.Vec wire.Field) (a : alloc.sync.Arc quorum.Quorum)
  (place : Std.Usize) (message : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec coordinator.Gathered) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Gathered) × Std.Usize) (alloc.vec.Vec coordinator.Gathered))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let b ← wire.Field.sends f q place
    if b
    then
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          v i
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
      let v2 ← wire.Field.sent_in f1 q1 place
      let s := alloc.vec.Vec.deref v2
      let length ← wire.len s
      let (g, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Gathered) v1 i
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          v i
      let i1 ← «at» + length
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := «at», «end» := i1 }
      let g1 ← coordinator.Gathered.take g f2 place s1
      let at1 ← «at» + length
      let v3 := index_mut_back g1
      ok (cont (iter1, v3, at1))
    else ok (cont (iter1, v1, «at»))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::take]: loop 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.take_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (a : alloc.sync.Arc quorum.Quorum) (v1 : alloc.vec.Vec coordinator.Gathered)
  (place : Std.Usize) (message : Slice Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec coordinator.Gathered)
  := do
  loop
    (fun (iter1, v2, at1) => coordinator.Round.take_loop1.body v a place
      message iter1 v2 at1)
    (iter, v1, «at»)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::take]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.take
  (self : coordinator.Round) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit End) × coordinator.Round)
  := do
  let i := alloc.vec.Vec.len self.taken
  if place >= i
  then ok (core.result.Result.Err End.NoRun, self)
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.taken place
    if b
    then ok (core.result.Result.Err End.NoRun, self)
    else
      let i1 := alloc.vec.Vec.len self.fields
      let form ←
        coordinator.Round.take_loop0 { start := 0#usize, «end» := i1 }
          self.fields self.quorum place (alloc.vec.Vec.new wire.Vector)
      let s := alloc.vec.Vec.deref form
      let b1 ← wire.fits s message
      if b1
      then
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            self.taken place
        let i2 := alloc.vec.Vec.len self.fields
        let v := index_mut_back true
        let v1 ←
          coordinator.Round.take_loop1 { start := 0#usize, «end» := i2 }
            self.fields self.quorum self.gathered place message 0#usize
        ok (core.result.Result.Ok (), { self with gathered := v1, taken := v })
      else ok (core.result.Result.Err End.BadMessage, self)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::whole]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.whole_loop.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some place =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v place
    if b
    then ok (cont iter1)
    else ok (done false)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::whole]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.whole_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result Bool
  := do
  loop
    (fun iter1 => coordinator.Round.whole_loop.body v iter1)
    iter

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::whole]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.whole (self : coordinator.Round) : Result Bool := do
  let i := alloc.vec.Vec.len self.taken
  coordinator.Round.whole_loop { start := 0#usize, «end» := i } self.taken

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::sends]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.sends
  (self : coordinator.Round) (place : Std.Usize) : Result Bool := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let s := alloc.vec.Vec.deref self.fields
  let s1 ← wire.senders s
  quorum.Quorum.has q s1 place

/-- [moulin_majority_full::coordinator::blame]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.blame
  (quorum1 : quorum.Quorum) (place : Std.Usize) (answer : Slice Std.U8)
  (found : plan.Finding) :
  Result plan.Finding
  := do
  let own ← quorum.Quorum.point quorum1 place
  let i := Slice.len answer
  if i = 1#usize
  then
    let i1 ← Slice.index_usize answer 0#usize
    if i1 != own
    then
      let s := alloc.vec.Vec.deref quorum1.old
      let i2 ← Slice.index_usize answer 0#usize
      let b ← core.slice.Slice.contains core.cmp.PartialEqU8 s i2
      if b
      then
        let other ← Slice.index_usize answer 0#usize
        if own < other
        then
          let v ← alloc.vec.Vec.push found.pairs (own, other)
          ok { found with pairs := v }
        else
          let v ← alloc.vec.Vec.push found.pairs (other, own)
          ok { found with pairs := v }
      else
        let v ← alloc.vec.Vec.push found.cheaters own
        ok { found with cheaters := v }
    else
      let v ← alloc.vec.Vec.push found.cheaters own
      ok { found with cheaters := v }
  else
    let v ← alloc.vec.Vec.push found.cheaters own
    ok { found with cheaters := v }

/-- [moulin_majority_full::coordinator::put]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.put
  («private» : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (bytes : Slice Std.U8) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let (v, index_mut_back) ← Slice.index_mut_usize «private» place
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v bytes
  ok (index_mut_back v1)

/-- [moulin_majority_full::coordinator::hand_tags]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.hand_tags_loop.body
  (sender : Std.Usize) (rows : Slice Std.U8) (each : Std.Usize)
  (tags : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × Std.Usize) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some place =>
    if place != sender
    then
      let i ← each * place
      let i1 ← place + 1#usize
      let i2 ← each * i1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) rows
          { start := i, «end» := i2 }
      let private1 ← coordinator.put «private» place s
      let i3 ← «at» + wire.TAG
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) tags
          { start := «at», «end» := i3 }
      let private2 ← coordinator.put private1 place s1
      let at1 ← «at» + wire.TAG
      ok (cont (iter1, private2, at1))
    else ok (cont (iter1, «private», «at»))

/-- [moulin_majority_full::coordinator::hand_tags]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.hand_tags_loop
  (iter : core.ops.range.Range Std.Usize) (sender : Std.Usize)
  (rows : Slice Std.U8) (each : Std.Usize) (tags : Slice Std.U8)
  («private» : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1, at1) => coordinator.hand_tags_loop.body sender rows
      each tags iter1 private1 at1)
    (iter, «private», «at»)

/-- [moulin_majority_full::coordinator::hand_tags]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.hand_tags
  (field1 : wire.Field) (quorum1 : quorum.Quorum) (sender : Std.Usize)
  (rows : Slice Std.U8) (each : Std.Usize) (tags : Slice Std.U8)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let receivers ← wire.Field.takers field1 quorum1
  coordinator.hand_tags_loop receivers sender rows each tags «private» 0#usize

/-- [moulin_majority_full::coordinator::gets_piece]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.gets_piece
  (field1 : wire.Field) (quorum1 : quorum.Quorum) (sender : Std.Usize)
  (place : Std.Usize) :
  Result Bool
  := do
  let r ← wire.Field.route field1
  match r with
  | wire.Route.Listed => ok (place != sender)
  | wire.Route.Summed => ok (place != sender)
  | wire.Route.Echo _ => ok (place != sender)
  | wire.Route.Direct => ok (place != sender)
  | wire.Route.Dealt => wire.Field.deals field1 quorum1 sender place
  | wire.Route.Told => ok (place != sender)
  | wire.Route.Kept => ok (place != sender)
  | wire.Route.Added => ok (place != sender)
  | wire.Route.Spread _ => ok (place != sender)
  | wire.Route.Pack => ok (place != sender)
  | wire.Route.Give => ok (place != sender)

/-- [moulin_majority_full::coordinator::hand]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.hand_loop.body
  (field1 : wire.Field) (quorum1 : quorum.Quorum) (sender : Std.Usize)
  (entry : Slice Std.U8) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × Std.Usize) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some place =>
    let b ← coordinator.gets_piece field1 quorum1 sender place
    if b
    then
      let i ← «at» + length
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) entry
          { start := «at», «end» := i }
      let private1 ← coordinator.put «private» place s
      let at1 ← «at» + length
      ok (cont (iter1, private1, at1))
    else ok (cont (iter1, «private», «at»))

/-- [moulin_majority_full::coordinator::hand]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.hand_loop
  (iter : core.ops.range.Range Std.Usize) (field1 : wire.Field)
  (quorum1 : quorum.Quorum) (sender : Std.Usize) (entry : Slice Std.U8)
  (length : Std.Usize) («private» : Slice (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1, at1) => coordinator.hand_loop.body field1 quorum1
      sender entry length iter1 private1 at1)
    (iter, «private», «at»)

/-- [moulin_majority_full::coordinator::hand]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.hand
  (field1 : wire.Field) (quorum1 : quorum.Quorum) (sender : Std.Usize)
  (entry : Slice Std.U8) (length : Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let receivers ← wire.Field.takers field1 quorum1
  coordinator.hand_loop receivers field1 quorum1 sender entry length «private»
    0#usize

/-- [moulin_majority_full::coordinator::hand_out]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.hand_out_loop.body
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec
    Std.U8))) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)
    × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entries, common, «private»))
  | some sender =>
    let (v3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) entries sender
    let (entry, v4) := core.mem.replace v3 (alloc.vec.Vec.new Std.U8)
    let i2 := alloc.vec.Vec.len entry
    let i3 ←
      wire.Field.tags_in
        {
          kind := i,
          «name» := n,
          _fill := i1,
          entry := v,
          other_entry := v1,
          «from» := s,
          «to» := s1,
          packing := a,
          named := v2
        } quorum1 sender
    let bare ← i2 - i3
    let r ←
      wire.Field.route
        {
          kind := i,
          «name» := n,
          _fill := i1,
          entry := v,
          other_entry := v1,
          «from» := s,
          «to» := s1,
          packing := a,
          named := v2
        }
    match r with
    | wire.Route.Listed =>
      let s2 := alloc.vec.Vec.deref entry
      let common1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s2
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common1, «private»))
    | wire.Route.Summed =>
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, «private»))
    | wire.Route.Echo _ =>
      let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) entry { start := bare }
      let private1 ←
        coordinator.hand_tags
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1 sender s2 0#usize s3 «private»
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) entry { «end» := bare }
      let common1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s4
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common1, private1))
    | wire.Route.Direct =>
      let s2 := alloc.vec.Vec.deref entry
      let s3 ←
        wire.Field.entry_of
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1 sender
      let i4 ← wire.len s3
      let private1 ←
        coordinator.hand
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1 sender s2 i4 «private»
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, private1))
    | wire.Route.Dealt =>
      let s2 := alloc.vec.Vec.deref entry
      let s3 ←
        wire.Field.entry_of
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1 sender
      let i4 ← wire.len s3
      let private1 ←
        coordinator.hand
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1 sender s2 i4 «private»
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, private1))
    | wire.Route.Told =>
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, «private»))
    | wire.Route.Kept =>
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, «private»))
    | wire.Route.Added =>
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, «private»))
    | wire.Route.Spread _ =>
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) entry { «end» := bare }
      let rows ←
        wire.Field.spread
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1 s2
      let v5 ←
        wire.Field.symbols
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1
      let each ← wire.Vector.len v5
      let v6 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) rows
      let s3 := alloc.vec.Vec.deref v6
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) entry { start := bare }
      let private1 ←
        coordinator.hand_tags
          {
            kind := i,
            «name» := n,
            _fill := i1,
            entry := v,
            other_entry := v1,
            «from» := s,
            «to» := s1,
            packing := a,
            named := v2
          } quorum1 sender s3 each s4 «private»
      let entry1 ← alloc.vec.Vec.truncate Global entry bare
      let entries1 := index_mut_back v4
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) entries1 sender
      let entries2 := index_mut_back1 entry1
      ok (cont (iter1, entries2, common, private1))
    | wire.Route.Pack =>
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, «private»))
    | wire.Route.Give =>
      let entries1 := index_mut_back v4
      ok (cont (iter1, entries1, common, «private»))

/-- [moulin_majority_full::coordinator::hand_out]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.hand_out_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (n : wire.Name)
  (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (entries : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) ×
    (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, entries1, common1, private1) => coordinator.hand_out_loop.body
      i n i1 v v1 s s1 a v2 quorum1 iter1 entries1 common1 private1)
    (iter, entries, common, «private»)

/-- [moulin_majority_full::coordinator::hand_out]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.hand_out
  (field1 : wire.Field) (quorum1 : quorum.Quorum)
  (entries : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) ×
    (Slice (alloc.vec.Vec Std.U8)))
  := do
  let senders ← quorum.Quorum.places quorum1 field1.from
  coordinator.hand_out_loop senders field1.kind field1.name field1._fill
    field1.entry field1.other_entry field1.from field1.to field1.packing
    field1.named quorum1 entries common «private»

/-- [moulin_majority_full::coordinator::write_sums]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.write_sums_loop.body
  (entry : Slice wire.Vector) (sums : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Slice.index_usize entry k
    let v1 ← Slice.index_usize sums k
    let s := alloc.vec.Vec.deref v1
    let out1 ← wire.Vector.write_words v out s
    ok (cont (iter1, out1))

/-- [moulin_majority_full::coordinator::write_sums]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.write_sums_loop
  (iter : core.ops.range.Range Std.Usize) (entry : Slice wire.Vector)
  (sums : Slice (alloc.vec.Vec Std.U64)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.write_sums_loop.body entry sums iter1
      out1)
    (iter, out)

/-- [moulin_majority_full::coordinator::write_sums]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.write_sums
  (entry : Slice wire.Vector) (sums : Slice (alloc.vec.Vec Std.U64))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len entry
  coordinator.write_sums_loop { start := 0#usize, «end» := i } entry sums out

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Gathered}::reply]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Gathered.reply
  (self : coordinator.Gathered) (field1 : wire.Field) (quorum1 : quorum.Quorum)
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) End) ×
    (alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let r ← wire.Field.route field1
  match self with
  | coordinator.Gathered.Entries entries =>
    match r with
    | wire.Route.Listed =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Summed =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Echo _ =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Direct =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Dealt =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Told => ok (core.result.Result.Ok entries, common, «private»)
    | wire.Route.Kept =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Added =>
      let s := alloc.vec.Vec.deref field1.entry
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) entries 0#usize
      let s1 := alloc.vec.Vec.deref v
      let b ← wire.fits s s1
      massert b
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) entries 0#usize
      let s2 := alloc.vec.Vec.deref v1
      let common1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s2
      ok (core.result.Result.Ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
        common1, «private»)
    | wire.Route.Spread _ =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Pack =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
    | wire.Route.Give =>
      let (entries1, common1, private1) ←
        coordinator.hand_out field1 quorum1 entries common «private»
      ok (core.result.Result.Ok entries1, common1, private1)
  | coordinator.Gathered.Sums sums =>
    match r with
    | wire.Route.Listed =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Summed =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Echo _ =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Direct =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Dealt =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Told =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Kept =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let kept ← coordinator.write_sums s s1 (alloc.vec.Vec.new Std.U8)
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ kept ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common, «private»)
    | wire.Route.Added =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Spread _ =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Pack =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
    | wire.Route.Give =>
      let s := alloc.vec.Vec.deref field1.entry
      let s1 := alloc.vec.Vec.deref sums
      let common1 ← coordinator.write_sums s s1 common
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, common1, «private»)
  | coordinator.Gathered.Revealed =>
    ok (core.result.Result.Err End.BadMessage, common, «private»)
  | coordinator.Gathered.Read read own =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
    match p.gives with
    | none => ok (core.result.Result.Err End.BadMessage, common, «private»)
    | some gives =>
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global gives
      let s := alloc.vec.Vec.deref own
      packed.routes.reply_read field1 g read s common «private»
  | coordinator.Gathered.Decoded dealt1 =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
    match p.deals with
    | none => ok (core.result.Result.Err End.BadMessage, common, «private»)
    | some deals =>
      let pd ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
      let (entries, private1) ← packed.routes.reply_decoded pd dealt1 «private»
      ok (core.result.Result.Ok entries, common, private1)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::rooms]: loop body 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.rooms_loop0_loop0.body
  (v : alloc.vec.Vec wire.Field) (a : alloc.sync.Arc quorum.Quorum)
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize) (strings : Bool)
  (room : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    (Bool × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (strings, room))
  | some i =>
    if strings
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          v i
      let r ← wire.Field.route f
      let b : Bool ←
        match r with
        | wire.Route.Listed => ok false
        | wire.Route.Summed => ok false
        | wire.Route.Echo _ => ok false
        | wire.Route.Direct => ok false
        | wire.Route.Dealt => ok true
        | wire.Route.Told => ok false
        | wire.Route.Kept => ok false
        | wire.Route.Added => ok false
        | wire.Route.Spread _ => ok false
        | wire.Route.Pack => ok true
        | wire.Route.Give => ok false
      if b
      then
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) v i
        let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
        let v1 ← wire.Field.private_in f1 q place
        let s := alloc.vec.Vec.deref v1
        let i1 ← wire.len s
        let room1 ← room + i1
        ok (cont (iter1, true, room1))
      else ok (cont (iter1, true, room))
    else
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          v i
      let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
      let v1 ← wire.Field.private_in f q place
      let s := alloc.vec.Vec.deref v1
      let i1 ← wire.len s
      let room1 ← room + i1
      ok (cont (iter1, false, room1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::rooms]: loop 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.rooms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (a : alloc.sync.Arc quorum.Quorum) (strings : Bool) (place : Std.Usize)
  (room : Std.Usize) :
  Result (Bool × Std.Usize)
  := do
  loop
    (fun (iter1, strings1, room1) => coordinator.Round.rooms_loop0_loop0.body v
      a place iter1 strings1 room1)
    (iter, strings, room)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::rooms]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.rooms_loop0.body
  (v : alloc.vec.Vec wire.Field) (a : alloc.sync.Arc quorum.Quorum)
  (iter : core.ops.range.Range Std.Usize) (strings : Bool)
  (rooms : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rooms)
  | some place =>
    let i := alloc.vec.Vec.len v
    let (strings1, room) ←
      coordinator.Round.rooms_loop0_loop0 { start := 0#usize, «end» := i } v a
        strings place 0#usize
    let v1 := alloc.vec.Vec.with_capacity Std.U8 room
    let rooms1 ← alloc.vec.Vec.push rooms v1
    ok (cont (iter1, strings1, rooms1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::rooms]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.rooms_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (a : alloc.sync.Arc quorum.Quorum) (strings : Bool)
  (rooms : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, strings1, rooms1) => coordinator.Round.rooms_loop0.body v a
      iter1 strings1 rooms1)
    (iter, strings, rooms)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::rooms]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.rooms
  (self : coordinator.Round) (strings : Bool) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let i ← quorum.Quorum.len q
  coordinator.Round.rooms_loop0 { start := 0#usize, «end» := i } self.fields
    self.quorum strings (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [moulin_majority_full::coordinator::blank]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.blank (round : Std.Usize) : Result link.Reply := do
  let a ← alloc.sync.Arc.new (alloc.vec.Vec.new Std.U8)
  ok { common := a, «private» := (alloc.vec.Vec.new Std.U8), round }

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::replies]: loop body 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.replies_loop0_loop0.body
  (round : Std.Usize) (common : alloc.sync.Arc (alloc.vec.Vec Std.U8))
  (readers : core.ops.range.Range Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec link.Reply) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec link.Reply)) (alloc.vec.Vec
    link.Reply))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some place =>
    if place < readers.start
    then
      let r ← coordinator.blank round
      let replies1 ← alloc.vec.Vec.push replies r
      ok (cont (iter1, «private», replies1))
    else
      if place >= readers.end
      then
        let r ← coordinator.blank round
        let replies1 ← alloc.vec.Vec.push replies r
        ok (cont (iter1, «private», replies1))
      else
        let (v, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) «private» place
        let (private1, v1) := core.mem.replace v (alloc.vec.Vec.new Std.U8)
        let a ←
          alloc.sync.Arc.Insts.CoreCloneClone.clone
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone common
        let replies1 ←
          alloc.vec.Vec.push replies
            ({ common := a, «private» := private1, round } : link.Reply)
        let private2 := index_mut_back v1
        ok (cont (iter1, private2, replies1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::replies]: loop 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.replies_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (common : alloc.sync.Arc (alloc.vec.Vec Std.U8))
  (readers : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec link.Reply) :
  Result (alloc.vec.Vec link.Reply)
  := do
  loop
    (fun (iter1, private1, replies1) =>
      coordinator.Round.replies_loop0_loop0.body round common readers iter1
      private1 replies1)
    (iter, «private», replies)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::replies]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.replies_loop0.body
  (v : alloc.vec.Vec wire.Field) (a : alloc.sync.Arc quorum.Quorum)
  (round : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec coordinator.Gathered) (common : alloc.vec.Vec Std.U8)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Gathered) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))) (core.result.Result (coordinator.Inbound × (alloc.vec.Vec
    link.Reply)) End))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let common1 ← alloc.sync.Arc.new common
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let s := alloc.vec.Vec.deref v
    let s1 ← wire.readers s
    let readers ← quorum.Quorum.places q s1
    let i := alloc.vec.Vec.len «private»
    let replies ←
      coordinator.Round.replies_loop0_loop0 { start := 0#usize, «end» := i }
        round «private» common1 readers (alloc.vec.Vec.new link.Reply)
    ok (done (core.result.Result.Ok ({ common := common1, held }, replies)))
  | some i =>
    let (g, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Gathered) v1 i
    let (gathered, g1) :=
      core.mem.replace g (coordinator.Gathered.Sums (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U64)))
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
    let (r, common1, s1) ← coordinator.Gathered.reply gathered f q common s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let held1 ← alloc.vec.Vec.push held val
      let private1 := deref_mut_back s1
      let v2 := index_mut_back g1
      ok (cont (iter1, v2, common1, private1, held1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Inbound × (alloc.vec.Vec link.Reply))
          (core.convert.FromSame End) residual
      ok (done r1)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::replies]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.replies_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (a : alloc.sync.Arc quorum.Quorum) (v1 : alloc.vec.Vec coordinator.Gathered)
  (round : Std.Usize) (common : alloc.vec.Vec Std.U8)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result (coordinator.Inbound × (alloc.vec.Vec link.Reply))
    End)
  := do
  loop
    (fun (iter1, v2, common1, private1, held1) =>
      coordinator.Round.replies_loop0.body v a round iter1 v2 common1 private1
      held1)
    (iter, v1, common, «private», held)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::replies]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.replies
  (self : coordinator.Round) (round : Std.Usize) :
  Result (core.result.Result (coordinator.Inbound × (alloc.vec.Vec link.Reply))
    End)
  := do
  let «private» ← coordinator.Round.rooms self false
  let i := alloc.vec.Vec.len self.fields
  coordinator.Round.replies_loop0 { start := 0#usize, «end» := i } self.fields
    self.quorum self.gathered round (alloc.vec.Vec.new Std.U8) «private»
    (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8)))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::told]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.told_loop.body
  (v : alloc.vec.Vec wire.Field) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let r ← wire.Field.route f
    let b : Bool ←
      match r with
      | wire.Route.Listed => ok false
      | wire.Route.Summed => ok false
      | wire.Route.Echo _ => ok false
      | wire.Route.Direct => ok false
      | wire.Route.Dealt => ok false
      | wire.Route.Told => ok true
      | wire.Route.Kept => ok false
      | wire.Route.Added => ok false
      | wire.Route.Spread _ => ok false
      | wire.Route.Pack => ok false
      | wire.Route.Give => ok false
    if b
    then ok (done o)
    else ok (cont iter1)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::told]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.told_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => coordinator.Round.told_loop.body v iter1)
    iter

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::told]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.told
  (self : coordinator.Round) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.fields
  coordinator.Round.told_loop { start := 0#usize, «end» := i } self.fields

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::strings]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Round.strings_loop.body
  (v : alloc.vec.Vec wire.Field) (a : alloc.sync.Arc quorum.Quorum)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec coordinator.Gathered)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Gathered) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some i =>
    let (g, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Gathered) v1 i
    let (gathered, g1) :=
      core.mem.replace g (coordinator.Gathered.Sums (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U64)))
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let r ← wire.Field.route f
    match gathered with
    | coordinator.Gathered.Entries entries =>
      match r with
      | wire.Route.Listed =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Summed =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Echo _ =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Direct =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Dealt =>
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) v i
        let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
        let (_, _, s1) ←
          coordinator.hand_out f1 q entries (alloc.vec.Vec.new Std.U8) s
        let private1 := deref_mut_back s1
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, private1))
      | wire.Route.Told =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Kept =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Added =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Spread _ =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Pack =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Give =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
    | coordinator.Gathered.Sums _ =>
      let v2 := index_mut_back g1
      ok (cont (iter1, v2, «private»))
    | coordinator.Gathered.Revealed =>
      let v2 := index_mut_back g1
      ok (cont (iter1, v2, «private»))
    | coordinator.Gathered.Read _ _ =>
      let v2 := index_mut_back g1
      ok (cont (iter1, v2, «private»))
    | coordinator.Gathered.Decoded dealt1 =>
      match r with
      | wire.Route.Listed =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Summed =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Echo _ =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Direct =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Dealt =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Told =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Kept =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Added =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Spread _ =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))
      | wire.Route.Pack =>
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) v i
        let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global f1.packing
        match p.deals with
        | none => let v2 := index_mut_back g1
                  ok (cont (iter1, v2, «private»))
        | some deals =>
          let pd ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
          let s1 ← packed.routes.sums_again_decoded pd dealt1 s
          let private1 := deref_mut_back s1
          let v2 := index_mut_back g1
          ok (cont (iter1, v2, private1))
      | wire.Route.Give =>
        let v2 := index_mut_back g1
        ok (cont (iter1, v2, «private»))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::strings]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Round.strings_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (a : alloc.sync.Arc quorum.Quorum) (v1 : alloc.vec.Vec coordinator.Gathered)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v2, private1) => coordinator.Round.strings_loop.body v a iter1
      v2 private1)
    (iter, v1, «private»)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Round}::strings]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Round.strings
  (self : coordinator.Round) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let «private» ← coordinator.Round.rooms self true
  let i := alloc.vec.Vec.len self.fields
  coordinator.Round.strings_loop { start := 0#usize, «end» := i } self.fields
    self.quorum self.gathered «private»

end moulin_majority_full
