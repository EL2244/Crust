-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.EngineDeal
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::engine::deal::copy_values]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.copy_values
  {F : Type} (fieldScalarInst : field.Scalar F) (into : Slice F)
  (bytes : Slice Std.U8) :
  Result (Slice F)
  := do
  let v ← wire.read_values fieldScalarInst bytes
  let s ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) s
  let i := Slice.len into
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F) v1
      { «end» := i }
  core.slice.Slice.copy_from_slice fieldScalarInst.coremarkerCopyInst into s1

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::name]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.name
  (self : engine.deal.Deal) : Result (alloc.vec.Vec Std.U8) := do
  if self.kept
  then
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 107#u8, 101#u8, 112#u8, 116#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  else
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 112#u8, 108#u8, 97#u8, 105#u8, 110#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::add_streams]: loop body 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.add_streams_loop0_loop0.body
  (link1 : link.Link) (label : Str) (pairs : Slice (Array Std.Usize 2#usize))
  («name» : alloc.vec.Vec Std.U8) (modulus : Array Std.U8 8#usize)
  (iter : core.ops.range.Range Std.Usize) (streams : alloc.vec.Vec hash.Stream)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Stream)) (alloc.vec.Vec hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done streams)
  | some k =>
    let a ← Slice.index_usize pairs k
    let i ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize pairs k
    let i1 ← Array.index_usize a1 1#usize
    let s := alloc.vec.Vec.deref «name»
    let s1 ← lift (Array.to_slice modulus)
    let s2 ← link.Link.stream_of_two link1 label i i1 s s1
    let streams1 ← alloc.vec.Vec.push streams s2
    ok (cont (iter1, streams1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::add_streams]: loop 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.add_streams_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (link1 : link.Link) (label : Str)
  (pairs : Slice (Array Std.Usize 2#usize)) («name» : alloc.vec.Vec Std.U8)
  (modulus : Array Std.U8 8#usize) (streams : alloc.vec.Vec hash.Stream) :
  Result (alloc.vec.Vec hash.Stream)
  := do
  loop
    (fun (iter1, streams1) => engine.deal.Deal.add_streams_loop0_loop0.body
      link1 label pairs «name» modulus iter1 streams1)
    (iter, streams)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::add_streams]: loop body 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.add_streams_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (link1 : link.Link)
  (label : Str) (adds : Bool) (pairs : Slice (Array Std.Usize 2#usize))
  (starts : Slice Std.Usize) (count : Std.Usize)
  («name» : alloc.vec.Vec Std.U8) (modulus : Array Std.U8 8#usize)
  (into : Slice F) (first : Std.Usize) :
  Result (ControlFlow ((Slice F) × Std.Usize) (Slice F))
  := do
  let i := Slice.len pairs
  if first < i
  then
    let i1 := Slice.len pairs
    let i2 ← i1 - first
    let last ← if i2 < 4#usize
               then ok (Slice.len pairs)
               else first + 4#usize
    let i3 ← last - first
    let streams := alloc.vec.Vec.with_capacity hash.Stream i3
    let streams1 ←
      engine.deal.Deal.add_streams_loop0_loop0
        { start := first, «end» := last } link1 label pairs «name» modulus
        streams
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.Usize) starts { start := first, «end» := last }
    let a := Array.repeat 4#usize adds
    let i4 ← last - first
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Bool)) a { «end» := i4 }
    let into1 ← hash.draws_into fieldScalarInst streams1 count into s s1
    ok (cont (into1, last))
  else ok (done into)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::add_streams]: loop 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.add_streams_loop0
  {F : Type} (fieldScalarInst : field.Scalar F) (link1 : link.Link)
  (label : Str) (adds : Bool) (pairs : Slice (Array Std.Usize 2#usize))
  (into : Slice F) (starts : Slice Std.Usize) (count : Std.Usize)
  («name» : alloc.vec.Vec Std.U8) (modulus : Array Std.U8 8#usize)
  (first : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (into1, first1) => engine.deal.Deal.add_streams_loop0.body
      fieldScalarInst link1 label adds pairs starts count «name» modulus into1
      first1)
    (into, first)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::add_streams]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.add_streams
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal)
  (link1 : link.Link) (label : Str) (adds : Bool)
  (pairs : Slice (Array Std.Usize 2#usize)) (into : Slice F)
  (starts : Slice Std.Usize) (count : Std.Usize) :
  Result (Slice F)
  := do
  let «name» ← engine.deal.Deal.name self
  let i ← fieldScalarInst.MODULUS
  let modulus ← lift (core.num.U64.to_le_bytes i)
  engine.deal.Deal.add_streams_loop0 fieldScalarInst link1 label adds pairs
    into starts count «name» modulus 0#usize

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::count]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.count
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal) :
  Result Std.Usize
  := do
  let i ← field.P
  let i1 ← fieldScalarInst.MODULUS
  if i1 = i
  then Array.index_usize self.counts 0#usize
  else Array.index_usize self.counts 1#usize

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::width]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.width
  (self : engine.deal.Deal) (quorum1 : quorum.Quorum) : Result Std.Usize := do
  let dealers ← quorum.Quorum.places quorum1 quorum.Side.Dealers
  let i ← dealers.end - dealers.start
  i - quorum1.f

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::dealings]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.dealings
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal)
  (quorum1 : quorum.Quorum) :
  Result Std.Usize
  := do
  let count ← engine.deal.Deal.count fieldScalarInst self
  let width ← engine.deal.Deal.width self quorum1
  let i ← count / width
  let i1 ← count % width
  let i2 ← if i1 = 0#usize
           then ok 0#usize
           else ok 1#usize
  i + i2

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop body 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal)
  (link1 : link.Link) (own : secret.Secret (alloc.vec.Vec F))
  (got : Slice Std.U8) (quorum1 : quorum.Quorum) (count : Std.Usize)
  (size : Std.Usize) (start : Std.Usize) (length : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (held : secret.Secret (alloc.vec.Vec F))
  (seeded : alloc.vec.Vec (Array Std.Usize 2#usize))
  (seeded_at : alloc.vec.Vec Std.Usize)
  (sent : alloc.vec.Vec (Array Std.Usize 2#usize))
  (sent_at : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F)) × (alloc.vec.Vec (Array Std.Usize 2#usize)) ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array Std.Usize 2#usize)) ×
    (alloc.vec.Vec Std.Usize)) ((secret.Secret (alloc.vec.Vec F)) ×
    (alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, seeded, seeded_at, sent, sent_at))
  | some i1 =>
    let i2 ← i1 - i
    let «at» ← count * i2
    if i1 = link1.place
    then
      let (v, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) held
      let i3 ← «at» + count
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F)
          v { start := «at», «end» := i3 }
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) own
      let s1 := alloc.vec.Vec.deref v1
      let s2 ←
        core.slice.Slice.copy_from_slice fieldScalarInst.coremarkerCopyInst s
          s1
      let v2 := index_mut_back s2
      let held1 := deref_mut_back v2
      ok (cont (iter1, held1, seeded, seeded_at, sent, sent_at))
    else
      let b ← quorum.Quorum.deals quorum1 self.to i1 link1.place
      if b
      then
        let (v, deref_mut_back) ←
          secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            fieldScalarInst.zeroizeDefaultIsZeroesInst) held
        let i3 ← «at» + count
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            F) v { start := «at», «end» := i3 }
        let i4 := alloc.vec.Vec.len sent
        let i5 ← size * i4
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) got
            { start := i5 }
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s1
            { start }
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s2
            { «end» := length }
        let s4 ← engine.deal.copy_values fieldScalarInst s s3
        let sent1 ←
          alloc.vec.Vec.push sent (Array.make 2#usize [ i1, link1.place ] :
            Array Std.Usize 2#usize)
        let sent_at1 ← alloc.vec.Vec.push sent_at «at»
        let v1 := index_mut_back s4
        let held1 := deref_mut_back v1
        ok (cont (iter1, held1, seeded, seeded_at, sent1, sent_at1))
      else
        let seeded1 ←
          alloc.vec.Vec.push seeded (Array.make 2#usize [ i1, link1.place ] :
            Array Std.Usize 2#usize)
        let seeded_at1 ← alloc.vec.Vec.push seeded_at «at»
        ok (cont (iter1, held, seeded1, seeded_at1, sent, sent_at))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop0
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal)
  (link1 : link.Link) (iter : core.ops.range.Range Std.Usize)
  (own : secret.Secret (alloc.vec.Vec F)) (got : Slice Std.U8)
  (quorum1 : quorum.Quorum) (count : Std.Usize) (size : Std.Usize)
  (start : Std.Usize) (length : Std.Usize) (i : Std.Usize)
  (held : secret.Secret (alloc.vec.Vec F))
  (seeded : alloc.vec.Vec (Array Std.Usize 2#usize))
  (seeded_at : alloc.vec.Vec Std.Usize)
  (sent : alloc.vec.Vec (Array Std.Usize 2#usize))
  (sent_at : alloc.vec.Vec Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec F)) × (alloc.vec.Vec (Array Std.Usize
    2#usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array Std.Usize
    2#usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, held1, seeded1, seeded_at1, sent1, sent_at1) =>
      engine.deal.Deal.points_loop0.body fieldScalarInst self link1 own got
      quorum1 count size start length i iter1 held1 seeded1 seeded_at1 sent1
      sent_at1)
    (iter, held, seeded, seeded_at, sent, sent_at)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop body 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (nodes : alloc.vec.Vec F)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some d =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) nodes d
    let v ← shamir.powers fieldScalarInst t width
    let table1 ← alloc.vec.Vec.push table v
    ok (cont (iter1, table1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec F)
  (width : Std.Usize) (table : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, table1) => engine.deal.Deal.points_loop1.body fieldScalarInst
      nodes width iter1 table1)
    (iter, table)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop body 3:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop2_loop0.body
  {F : Type} (table : alloc.vec.Vec (alloc.vec.Vec F)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some d =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) table d
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v r
    let row1 ← alloc.vec.Vec.push row t
    ok (cont (iter1, row1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop 3:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop2_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec F)) (r : Std.Usize)
  (row : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1) => engine.deal.Deal.points_loop2_loop0.body table r
      iter1 row1)
    (iter, row)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop body 2:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop2.body
  {F : Type} (nodes : alloc.vec.Vec F)
  (table : alloc.vec.Vec (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some r =>
    let i := alloc.vec.Vec.len nodes
    let row := alloc.vec.Vec.with_capacity F i
    let i1 := alloc.vec.Vec.len nodes
    let row1 ←
      engine.deal.Deal.points_loop2_loop0 { start := 0#usize, «end» := i1 }
        table r row
    let weights1 ← alloc.vec.Vec.push weights row1
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop 2:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop2
  {F : Type} (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec F)
  (table : alloc.vec.Vec (alloc.vec.Vec F))
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => engine.deal.Deal.points_loop2.body nodes table
      iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop body 4:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop3.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (points : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some _ =>
    let t ← fieldScalarInst.ZERO
    let points1 ←
      secret.SecretVec.push fieldScalarInst.zeroizeDefaultIsZeroesInst points t
    ok (cont (iter1, points1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]: loop 4:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.points_loop3
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (points : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, points1) => engine.deal.Deal.points_loop3.body fieldScalarInst
      iter1 points1)
    (iter, points)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::points]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.points
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal)
  (link1 : link.Link) (own : secret.Secret (alloc.vec.Vec F))
  (form : Slice wire.Vector) (got : Slice Std.U8) (room : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let count ← engine.deal.Deal.dealings fieldScalarInst self q
  let i ← field.P
  let i1 ← fieldScalarInst.MODULUS
  let vector ← if i1 = i
               then ok 0#usize
               else ok 1#usize
  let size ← wire.len form
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      wire.Vector) form { «end» := vector }
  let start ← wire.len s
  let v ← Slice.index_usize form vector
  let length ← wire.Vector.len v
  let dealers ← quorum.Quorum.places quorum1 quorum.Side.Dealers
  let i2 ← dealers.end - dealers.start
  let i3 ← count * i2
  let t ← fieldScalarInst.ZERO
  let v1 ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i3
  let held ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  let (held1, seeded, seeded_at, sent, sent_at) ←
    engine.deal.Deal.points_loop0 fieldScalarInst self link1 dealers own got
      quorum1 count size start length dealers.start held (alloc.vec.Vec.new
      (Array Std.Usize 2#usize)) (alloc.vec.Vec.new Std.Usize)
      (alloc.vec.Vec.new (Array Std.Usize 2#usize)) (alloc.vec.Vec.new
      Std.Usize)
  let s1 := alloc.vec.Vec.deref seeded
  let (v2, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) held1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 := alloc.vec.Vec.deref seeded_at
  let s4 ←
    engine.deal.Deal.add_streams fieldScalarInst self link1 (Rust.toStr "point")
      true s1 s2 s3 count
  let s5 := alloc.vec.Vec.deref sent
  let v3 := deref_mut_back1 s4
  let held2 := deref_mut_back v3
  let (v4, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) held2
  let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
  let s7 := alloc.vec.Vec.deref sent_at
  let s8 ←
    engine.deal.Deal.add_streams fieldScalarInst self link1 (Rust.toStr "deal")
      false s5 s6 s7 count
  let v5 ← quorum.Quorum.points quorum1 quorum.Side.Dealers
  let s9 := alloc.vec.Vec.deref v5
  let nodes ← shamir.numbers fieldScalarInst s9
  let width ← engine.deal.Deal.width self quorum1
  let i4 := alloc.vec.Vec.len nodes
  let table := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i4
  let i5 := alloc.vec.Vec.len nodes
  let v6 := deref_mut_back3 s8
  let held3 := deref_mut_back2 v6
  let table1 ←
    engine.deal.Deal.points_loop1 fieldScalarInst
      { start := 0#usize, «end» := i5 } nodes width table
  let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) width
  let weights1 ←
    engine.deal.Deal.points_loop2 { start := 0#usize, «end» := width } nodes
      table1 weights
  let i6 ← engine.deal.Deal.count fieldScalarInst self
  let i7 ← i6 + room
  let v7 := alloc.vec.Vec.with_capacity F i7
  let points ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v7
  let i8 ← engine.deal.Deal.count fieldScalarInst self
  let points1 ←
    engine.deal.Deal.points_loop3 fieldScalarInst
      { start := 0#usize, «end» := i8 } points
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) held3
  let s10 := alloc.vec.Vec.deref v8
  let s11 := alloc.vec.Vec.deref weights1
  let (v9, deref_mut_back4) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) points1
  let (s12, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v9)
  let s13 ←
    shamir.mix fieldScalarInst s10 count s11 s12
      (Array.make 2#usize [ width, 1#usize ])
  let v10 := deref_mut_back5 s13
  ok (deref_mut_back4 v10)

/-- [moulin_majority_full::engine::deal::within]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.within
  (places : core.ops.range.Range Std.Usize) (place : Std.Usize) :
  Result Bool
  := do
  if places.start <= place
  then ok (place < places.end)
  else ok false

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::take_entries]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.take_entries
  (self : engine.deal.Deal) (link1 : link.Link)
  (p : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
  (alloc.vec.Vec field.Fq)))) (form : Slice wire.Vector) (got : Slice Std.U8)
  (room : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fq)))
  := do
  let (own, own_q) := p
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let r ← quorum.Quorum.places q self.to
  let b ← engine.deal.within r link1.place
  if b
  then
    let s ←
      engine.deal.Deal.points field.Fp.Insts.Moulin_majority_fullFieldScalar
        self link1 own form got room
    let s1 ←
      engine.deal.Deal.points field.Fq.Insts.Moulin_majority_fullFieldScalar
        self link1 own_q form got 0#usize
    ok (s, s1)
  else
    let s ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
    let s1 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fq)
    ok (s, s1)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::take_at]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.take_at
  (self : engine.deal.Deal) (link1 : link.Link)
  (own : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
  (alloc.vec.Vec field.Fq)))) (received : link.received.Received)
  (i : Std.Usize) (room : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fq)))
  := do
  let f ← link.received.Received.field received i
  let s := alloc.vec.Vec.deref f.entry
  let s1 ← link.received.Received.private received i
  engine.deal.Deal.take_entries self link1 own s s1 room

/-- [moulin_majority_full::engine::deal::own_point]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.own_point
  (link1 : link.Link) (places : core.ops.range.Range Std.Usize) :
  Result Std.U8
  := do
  let b ← engine.deal.within places link1.place
  if b
  then link.Link.party link1
  else ok 0#u8

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop body 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop0.body
  (self : engine.deal.Deal) (link1 : link.Link) (quorum1 : quorum.Quorum)
  (iter : core.ops.range.Range Std.Usize) (sent : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sent)
  | some j =>
    let b ← quorum.Quorum.deals quorum1 self.to link1.place j
    if b
    then let sent1 ← alloc.vec.Vec.push sent j
         ok (cont (iter1, sent1))
    else ok (cont (iter1, sent))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop0
  (self : engine.deal.Deal) (link1 : link.Link)
  (iter : core.ops.range.Range Std.Usize) (quorum1 : quorum.Quorum)
  (sent : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, sent1) => engine.deal.Deal.rows_loop0.body self link1 quorum1
      iter1 sent1)
    (iter, sent)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop body 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop1.body
  (link1 : link.Link) (quorum1 : quorum.Quorum) (count : Std.Usize)
  (seeded : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) (nodes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, starts, nodes))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        seeded k
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ link1.place, i ] : Array
        Std.Usize 2#usize)
    let i1 ← count * k
    let starts1 ← alloc.vec.Vec.push starts i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        seeded k
    let i3 ← quorum.Quorum.point quorum1 i2
    let nodes1 ← alloc.vec.Vec.push nodes i3
    ok (cont (iter1, pairs1, starts1, nodes1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop1
  (link1 : link.Link) (iter : core.ops.range.Range Std.Usize)
  (quorum1 : quorum.Quorum) (count : Std.Usize)
  (seeded : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) (nodes : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)
    × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, pairs1, starts1, nodes1) => engine.deal.Deal.rows_loop1.body
      link1 quorum1 count seeded iter1 pairs1 starts1 nodes1)
    (iter, pairs, starts, nodes)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop body 2:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop2.body
  (quorum1 : quorum.Quorum) (sent : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        sent k
    let i1 ← quorum.Quorum.point quorum1 i
    let parties1 ← alloc.vec.Vec.push parties i1
    ok (cont (iter1, parties1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop 2:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop2
  (iter : core.ops.range.Range Std.Usize) (quorum1 : quorum.Quorum)
  (sent : alloc.vec.Vec Std.Usize) (parties : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, parties1) => engine.deal.Deal.rows_loop2.body quorum1 sent
      iter1 parties1)
    (iter, parties)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop body 3:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop3.body
  {F : Type} (fieldScalarInst : field.Scalar F) (nodes : alloc.vec.Vec F)
  (parties : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let s := alloc.vec.Vec.deref nodes
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) parties k
    let v ← shamir.lagrange fieldScalarInst s t
    let weights1 ← alloc.vec.Vec.push weights v
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop 3:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop3
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec F)
  (parties : alloc.vec.Vec F) (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => engine.deal.Deal.rows_loop3.body fieldScalarInst
      nodes parties iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop body 4:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop4.body
  (link1 : link.Link) (count : Std.Usize) (sent : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, starts))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        sent k
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ link1.place, i ] : Array
        Std.Usize 2#usize)
    let i1 ← k + 1#usize
    let i2 ← count * i1
    let starts1 ← alloc.vec.Vec.push starts i2
    ok (cont (iter1, pairs1, starts1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]: loop 4:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.rows_loop4
  (link1 : link.Link) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) (sent : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, pairs1, starts1) => engine.deal.Deal.rows_loop4.body link1
      count sent iter1 pairs1 starts1)
    (iter, pairs, starts)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::rows]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.rows
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal)
  (link1 : link.Link) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let count ← engine.deal.Deal.dealings fieldScalarInst self q
  let seeded ← quorum.Quorum.seeded quorum1 self.to link1.place
  let places ← quorum.Quorum.places quorum1 self.to
  let sent ←
    engine.deal.Deal.rows_loop0 self link1 places quorum1 (alloc.vec.Vec.new
      Std.Usize)
  let i := alloc.vec.Vec.len seeded
  let i1 ← count * i
  let t ← fieldScalarInst.ZERO
  let v ← alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i1
  let given ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i2 := alloc.vec.Vec.len seeded
  let (pairs, starts, nodes) ←
    engine.deal.Deal.rows_loop1 link1 { start := 0#usize, «end» := i2 } quorum1
      count seeded (alloc.vec.Vec.new (Array Std.Usize 2#usize))
      (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref pairs
  let (v1, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) given
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 := alloc.vec.Vec.deref starts
  let s3 ←
    engine.deal.Deal.add_streams fieldScalarInst self link1 (Rust.toStr "point")
      true s s1 s2 count
  let s4 := alloc.vec.Vec.deref nodes
  let nodes1 ← shamir.numbers fieldScalarInst s4
  let i3 := alloc.vec.Vec.len sent
  let i4 ← 1#usize + i3
  let parties := alloc.vec.Vec.with_capacity Std.U8 i4
  let i5 ← engine.deal.own_point link1 places
  let parties1 ← alloc.vec.Vec.push parties i5
  let i6 := alloc.vec.Vec.len sent
  let v2 := deref_mut_back1 s3
  let given1 := deref_mut_back v2
  let parties2 ←
    engine.deal.Deal.rows_loop2 { start := 0#usize, «end» := i6 } quorum1 sent
      parties1
  let s5 := alloc.vec.Vec.deref parties2
  let parties3 ← shamir.numbers fieldScalarInst s5
  let i7 := alloc.vec.Vec.len parties3
  let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i7
  let i8 := alloc.vec.Vec.len parties3
  let weights1 ←
    engine.deal.Deal.rows_loop3 fieldScalarInst
      { start := 0#usize, «end» := i8 } nodes1 parties3 weights
  let i9 := alloc.vec.Vec.len weights1
  let i10 ← count * i9
  let t1 ← fieldScalarInst.ZERO
  let v3 ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t1 i10
  let formed ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v3
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) given1
  let s6 := alloc.vec.Vec.deref v4
  let s7 := alloc.vec.Vec.deref weights1
  let (v5, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) formed
  let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let s9 ←
    shamir.mix fieldScalarInst s6 count s7 s8
      (Array.make 2#usize [ 1#usize, count ])
  core.mem.drop given1
  let i11 := alloc.vec.Vec.len sent
  let pairs1 := alloc.vec.Vec.with_capacity (Array Std.Usize 2#usize) i11
  let i12 := alloc.vec.Vec.len sent
  let starts1 := alloc.vec.Vec.with_capacity Std.Usize i12
  let i13 := alloc.vec.Vec.len sent
  let v6 := deref_mut_back3 s9
  let formed1 := deref_mut_back2 v6
  let (pairs2, starts2) ←
    engine.deal.Deal.rows_loop4 link1 { start := 0#usize, «end» := i13 } count
      sent pairs1 starts1
  let s10 := alloc.vec.Vec.deref pairs2
  let (v7, deref_mut_back4) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) formed1
  let (s11, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v7)
  let s12 := alloc.vec.Vec.deref starts2
  let s13 ←
    engine.deal.Deal.add_streams fieldScalarInst self link1 (Rust.toStr "deal") true
      s10 s11 s12 count
  let v8 := deref_mut_back5 s13
  ok (deref_mut_back4 v8)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::field]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.field
  (self : engine.deal.Deal) (quorum1 : quorum.Quorum) : Result wire.Field := do
  let i ←
    engine.deal.Deal.dealings field.Fp.Insts.Moulin_majority_fullFieldScalar
      self quorum1
  let v ← wire.Vector.values i
  let i1 ←
    engine.deal.Deal.dealings field.Fq.Insts.Moulin_majority_fullFieldScalar
      self quorum1
  let v1 ← wire.Vector.values_q i1
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ v, v1 ] : Array wire.Vector
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let f ← wire.Field.of wire.Route.Dealt ret
  wire.Field.between f quorum.Side.Dealers self.to

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::send]: loop body 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.send_loop.body
  (rows : secret.Secret (alloc.vec.Vec field.Fp))
  (rows_q : secret.Secret (alloc.vec.Vec field.Fq)) (i : Std.Usize)
  (i1 : Std.U32) (i2 : Std.U64) (form_q : wire.Vector)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (wire.Vector × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (form_q, out))
  | some k =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) rows
    let i3 ← i * k
    let i4 ← k + 1#usize
    let i5 ← i * i4
    let string ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
        v { start := i3, «end» := i5 }
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) rows_q
    let i6 ← form_q.count * k
    let i7 ← k + 1#usize
    let i8 ← form_q.count * i7
    let string_q ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fq)
        v1 { start := i6, «end» := i8 }
    let out1 ←
      wire.Vector.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar
        { count := i, bits := i1, modulus := i2 } out string
    let out2 ←
      wire.Vector.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar
        form_q out1 string_q
    ok (cont (iter1, out2))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::send]: loop 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.send_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec field.Fp))
  (rows_q : secret.Secret (alloc.vec.Vec field.Fq)) (i : Std.Usize)
  (i1 : Std.U32) (i2 : Std.U64) (form_q : wire.Vector)
  (out : alloc.vec.Vec Std.U8) :
  Result (wire.Vector × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => engine.deal.Deal.send_loop.body rows rows_q i i1 i2
      form_q iter1 out1)
    (iter, out)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::send]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.send
  (self : engine.deal.Deal) (link1 : link.Link) :
  Result (((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fq))) × (alloc.vec.Vec Std.U8))
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let b ← quorum.Quorum.is_dealer q link1.place
  if b
  then
    let rows ←
      engine.deal.Deal.rows field.Fp.Insts.Moulin_majority_fullFieldScalar self
        link1
    let rows_q ←
      engine.deal.Deal.rows field.Fq.Insts.Moulin_majority_fullFieldScalar self
        link1
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
    let field1 ← engine.deal.Deal.field self q1
    let form ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        field1.entry 0#usize
    let form_q ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        field1.entry 1#usize
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) rows
    let i := alloc.vec.Vec.len v
    let strings ← i / form.count
    let i1 ← wire.Vector.len form
    let i2 ← wire.Vector.len form_q
    let i3 ← i1 + i2
    let i4 ← strings * i3
    let out := alloc.vec.Vec.with_capacity Std.U8 i4
    let (form_q1, out1) ←
      engine.deal.Deal.send_loop { start := 1#usize, «end» := strings } rows
        rows_q form.count form.bits form.modulus form_q out
    let v1 := alloc.vec.Vec.with_capacity field.Fp form.count
    let own ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let v2 := alloc.vec.Vec.with_capacity field.Fq form_q1.count
    let own_q ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) v2
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) rows
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        field.Fp) v3 { «end» := form.count }
    let own1 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        own s
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) rows_q
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        field.Fq) v4 { «end» := form_q1.count }
    let own_q1 ←
      secret.SecretVec.extend_from_slice field.Fq.Insts.ZeroizeDefaultIsZeroes
        own_q s1
    ok ((own1, own_q1), out1)
  else
    let s ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
    let s1 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fq)
    ok ((s, s1), alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::new]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.new
  (kept : Bool) («to» : quorum.Side) (counts : Array Std.Usize 2#usize) :
  Result engine.deal.Deal
  := do
  ok { kept, counts, «to» }

/-- [moulin_majority_full::engine::deal::{impl core::clone::Clone for moulin_majority_full::engine::deal::Deal}::clone]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.Insts.CoreCloneClone.clone
  (self : engine.deal.Deal) : Result engine.deal.Deal := do
  ok self

/-- Trait implementation: [moulin_majority_full::engine::deal::{impl core::clone::Clone for moulin_majority_full::engine::deal::Deal}]
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.deal.Deal.Insts.CoreCloneClone : core.clone.Clone engine.deal.Deal
  := {
  clone := engine.deal.Deal.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::engine::deal::{impl core::marker::Copy for moulin_majority_full::engine::deal::Deal}]
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.deal.Deal.Insts.CoreMarkerCopy : core.marker.Copy engine.deal.Deal
  := {
  cloneInst := engine.deal.Deal.Insts.CoreCloneClone
}

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::totals]: loop body 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.totals_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (own : Slice F)
  (powers : alloc.vec.Vec F) (total : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let i := alloc.vec.Vec.len v
    if i < total
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) powers m
      let t1 ← Slice.index_usize own k
      let t2 ← fieldScalarInst.coreopsarithMulInst.mul t t1
      let out1 ←
        secret.SecretVec.push fieldScalarInst.zeroizeDefaultIsZeroesInst out t2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::totals]: loop 1:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.totals_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (own : Slice F)
  (powers : alloc.vec.Vec F) (total : Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) (k : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => engine.deal.Deal.totals_loop0_loop0.body
      fieldScalarInst own powers total k iter1 out1)
    (iter, out)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::totals]: loop body 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.deal.Deal.totals_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (own : Slice F)
  (powers : alloc.vec.Vec F) (total : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := alloc.vec.Vec.len powers
    let out1 ←
      engine.deal.Deal.totals_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := i } own powers total out k
    ok (cont (iter1, out1))

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::totals]: loop 0:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.deal.Deal.totals_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (own : Slice F)
  (powers : alloc.vec.Vec F) (total : Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => engine.deal.Deal.totals_loop0.body fieldScalarInst
      own powers total iter1 out1)
    (iter, out)

/-- [moulin_majority_full::engine::deal::{moulin_majority_full::engine::deal::Deal}::totals]:
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
def _root_.moulin_majority_full.engine.deal.Deal.totals
  {F : Type} (fieldScalarInst : field.Scalar F) (self : engine.deal.Deal)
  (link1 : link.Link) (own : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i ← link.Link.party link1
  let i1 ← lift (UScalar.hcast .I64 i)
  let t ← fieldScalarInst.small i1
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let i2 ← engine.deal.Deal.width self q
  let powers ← shamir.powers fieldScalarInst t i2
  let total ← engine.deal.Deal.count fieldScalarInst self
  let i3 := Slice.len own
  let i4 := alloc.vec.Vec.len powers
  let i5 ← i3 * i4
  let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize total i5
  let v := alloc.vec.Vec.with_capacity F i6
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i7 := Slice.len own
  engine.deal.Deal.totals_loop0 fieldScalarInst
    { start := 0#usize, «end» := i7 } own powers total out

end moulin_majority_full
