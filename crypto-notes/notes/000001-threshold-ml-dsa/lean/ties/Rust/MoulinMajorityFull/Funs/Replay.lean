-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Audit
import Rust.MoulinMajorityFull.Funs.CoordinatorRelay
import Rust.MoulinMajorityFull.Funs.CoordinatorRound
import Rust.MoulinMajorityFull.Funs.CoreSrcOption
import Rust.MoulinMajorityFull.Funs.CoreSrcSliceCmp
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.PackedGiven
import Rust.MoulinMajorityFull.Funs.PackedReveal
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Course
import Rust.MoulinMajorityFull.Models.CourseTypes
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Coordinator
import Rust.MoulinMajorityFull.Types.CoordinatorInbound
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkLine
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Replay
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::new]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.new
  (task1 : task.Task) (quorum1 : alloc.sync.Arc quorum.Quorum)
  (params1 : Std.Usize) :
  Result replay.Log
  := do
  ok
    {
      task := task1,
      quorum := quorum1,
      params := params1,
      sent :=
        (alloc.vec.Vec.new (alloc.vec.Vec (Option (Array Std.U8 64#usize)))),
      commons := (alloc.vec.Vec.new (alloc.sync.Arc (alloc.vec.Vec Std.U8))),
      deal := (alloc.vec.Vec.new wire.Field),
      told := (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8))),
      privates := (alloc.vec.Vec.new replay.Kept),
      fields := (alloc.vec.Vec.new wire.Field)
    }

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::open]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.open
  (self : replay.Log) (fields : Slice wire.Field) : Result replay.Log := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let i ← quorum.Quorum.len q
  let v ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneArray 64#usize core.clone.CloneU8)) none i
  let v1 ← alloc.vec.Vec.push self.sent v
  let i1 := alloc.vec.Vec.len v1
  let v2 ←
    if i1 = 2#usize
    then alloc.slice.Slice.to_vec wire.Field.Insts.CoreCloneClone fields
    else ok self.deal
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq q1.kind task.Kind.Packed
  if b
  then
    let v3 ← alloc.slice.Slice.to_vec wire.Field.Insts.CoreCloneClone fields
    ok { self with sent := v1, deal := v2, fields := v3 }
  else ok { self with sent := v1, deal := v2 }

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::owing]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.owing_loop.body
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

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::owing]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.owing_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (owing : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, owing1) => replay.Inquiry.owing_loop.body v iter1 owing1)
    (iter, owing)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::owing]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.owing
  (self : replay.Inquiry) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.answered
  replay.Inquiry.owing_loop { start := 0#usize, «end» := i } self.answered
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::sent]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.impl.sent
  (self : replay.Log) (place : Std.Usize) (hash1 : Array Std.U8 64#usize) :
  Result replay.Log
  := do
  let i := alloc.vec.Vec.len self.sent
  let last ← i - 1#usize
  let (v, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Option (Array Std.U8 64#usize)))) self.sent last
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      (Array Std.U8 64#usize))) v place
  let v1 := index_mut_back1 (some hash1)
  let v2 := index_mut_back v1
  ok { self with sent := v2 }

/-- [moulin_majority_full::replay::untagged]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.untagged_loop.body
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize)
  (message : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bare : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bare)
  | some i =>
    let field1 ← Slice.index_usize fields i
    let form ← wire.Field.sent_in field1 quorum1 place
    let tags ← wire.Field.tags_in field1 quorum1 place
    let s := alloc.vec.Vec.deref form
    let i1 ← wire.len s
    let «end» ← «at» + i1
    let i2 ← «end» - tags
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := «at», «end» := i2 }
    let bare1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bare s1
    ok (cont (iter1, bare1, «end»))

/-- [moulin_majority_full::replay::untagged]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.untagged_loop
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (quorum1 : quorum.Quorum) (place : Std.Usize) (message : Slice Std.U8)
  (bare : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bare1, at1) => replay.untagged_loop.body fields quorum1 place
      message iter1 bare1 at1)
    (iter, bare, «at»)

/-- [moulin_majority_full::replay::untagged]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.untagged
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize)
  (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len message
  let bare := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len fields
  let bare1 ←
    replay.untagged_loop { start := 0#usize, «end» := i1 } fields quorum1 place
      message bare 0#usize
  let s := alloc.vec.Vec.deref bare1
  hash.hash_long (Rust.toStr "message") s

/-- [moulin_majority_full::replay::kept_parts]: loop body 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.kept_parts_loop0_loop0.body
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (whole : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done whole)
  | some i =>
    let f ← Slice.index_usize fields i
    let v ← wire.Field.private_in f quorum1 place
    let s := alloc.vec.Vec.deref v
    let i1 ← wire.len s
    let whole1 ← whole + i1
    ok (cont (iter1, whole1))

/-- [moulin_majority_full::replay::kept_parts]: loop 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.kept_parts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (quorum1 : quorum.Quorum) (place : Std.Usize) (whole : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, whole1) => replay.kept_parts_loop0_loop0.body fields quorum1
      place iter1 whole1)
    (iter, whole)

/-- [moulin_majority_full::replay::kept_parts]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.kept_parts_loop0.body
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum)
  (replies : Slice link.Reply) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (formed : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, formed))
  | some place =>
    let i := Slice.len fields
    let whole ←
      replay.kept_parts_loop0_loop0 { start := 0#usize, «end» := i } fields
        quorum1 place 0#usize
    let r ← Slice.index_usize replies place
    let i1 := alloc.vec.Vec.len r.private
    let formed1 ← alloc.vec.Vec.push formed (whole = i1)
    if whole = i1
    then let v1 ← alloc.vec.Vec.push v none
         ok (cont (iter1, v1, formed1))
    else
      let r1 ← Slice.index_usize replies place
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 r1.private
      let v2 ← alloc.vec.Vec.push v (some v1)
      ok (cont (iter1, v2, formed1))

/-- [moulin_majority_full::replay::kept_parts]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.kept_parts_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (quorum1 : quorum.Quorum) (replies : Slice link.Reply)
  (v : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (formed : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec
    Bool))
  := do
  loop
    (fun (iter1, v1, formed1) => replay.kept_parts_loop0.body fields quorum1
      replies iter1 v1 formed1)
    (iter, v, formed)

/-- [moulin_majority_full::replay::kept_parts]: loop body 3:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.kept_parts_loop1_loop0.body
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum)
  (replies : Slice link.Reply) (formed : alloc.vec.Vec Bool) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (starts : alloc.vec.Vec Std.Usize)
  (given : Bool) (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec
    Std.Usize) × Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (starts, given, bytes))
  | some place =>
    let f ← Slice.index_usize fields i
    let v ← wire.Field.private_in f quorum1 place
    let s := alloc.vec.Vec.deref v
    let length ← wire.len s
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) formed
        place
    let (given1, bytes1, iter2) ←
      if b
      then
        do
        let v1 ←
          if given
          then alloc.vec.Vec.push bytes (alloc.vec.Vec.new Std.U8)
          else
            do
            let r ← Slice.index_usize replies place
            let i1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) starts place
            let i2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) starts place
            let i3 ← i2 + length
            let s1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U8) r.private { start := i1, «end» := i3 }
            let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
            alloc.vec.Vec.push bytes v2
        ok (given, v1, iter1)
      else
        do
        let bytes2 ← alloc.vec.Vec.push bytes (alloc.vec.Vec.new Std.U8)
        ok (given, bytes2, iter1)
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts place
    let i2 ← i1 + length
    let starts1 := index_mut_back i2
    ok (cont (iter2, starts1, given1, bytes1))

/-- [moulin_majority_full::replay::kept_parts]: loop 3:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.kept_parts_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (quorum1 : quorum.Quorum) (replies : Slice link.Reply)
  (formed : alloc.vec.Vec Bool) (starts : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (given : Bool) (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  :
  Result ((alloc.vec.Vec Std.Usize) × Bool × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  loop
    (fun (iter1, starts1, given1, bytes1) => replay.kept_parts_loop1_loop0.body
      fields quorum1 replies formed i iter1 starts1 given1 bytes1)
    (iter, starts, given, bytes)

/-- [moulin_majority_full::replay::kept_parts]: loop body 2:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.kept_parts_loop1.body
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum)
  (held : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (replies : Slice link.Reply) (formed : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec replay.Part)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    replay.Part) × (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec replay.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let f ← Slice.index_usize fields i
    let f1 ← Slice.index_usize fields i
    let r ← wire.Field.route f1
    let b : Bool ←
      match r with
      | wire.Route.Listed => ok false
      | wire.Route.Summed => ok false
      | wire.Route.Echo _ => ok false
      | wire.Route.Direct => ok false
      | wire.Route.Dealt => ok false
      | wire.Route.Told => ok false
      | wire.Route.Kept => ok false
      | wire.Route.Added => ok false
      | wire.Route.Spread _ => ok false
      | wire.Route.Pack => ok false
      | wire.Route.Give => ok true
    let given : Bool ←
      if b
      then
        do
        let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global f.packing
        let b1 := core.option.Option.is_some p.gives
        if b1
        then let i1 := Slice.len held
             ok (i < i1)
        else ok false
      else ok false
    let i1 := Slice.len replies
    let (starts1, given1, bytes) ←
      replay.kept_parts_loop1_loop0 { start := 0#usize, «end» := i1 } fields
        quorum1 replies formed starts i given (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    let f2 ← Slice.index_usize fields i
    let r1 ← wire.Field.route f2
    let b1 : Bool ←
      match r1 with
      | wire.Route.Listed => ok false
      | wire.Route.Summed => ok false
      | wire.Route.Echo _ => ok true
      | wire.Route.Direct => ok false
      | wire.Route.Dealt => ok false
      | wire.Route.Told => ok false
      | wire.Route.Kept => ok false
      | wire.Route.Added => ok false
      | wire.Route.Spread _ => ok false
      | wire.Route.Pack => ok false
      | wire.Route.Give => ok false
    if b1
    then ok (cont (iter1, v, starts1))
    else
      let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global f.packing
      match p.gives with
      | none =>
        let v1 ← alloc.vec.Vec.push v (replay.Part.Bytes bytes)
        ok (cont (iter1, v1, starts1))
      | some gives =>
        if given1
        then
          let a ←
            alloc.sync.Arc.Insts.CoreCloneClone.clone
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone gives
          let p1 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global f.packing
          let v1 ←
            alloc.vec.CloneVec.clone packed.reveal.Reveal.Insts.CoreCloneClone
              p1.reveals
          let v2 ← Slice.index_usize held i
          let v3 ←
            alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
              core.clone.CloneU8) v2
          let v4 ← alloc.vec.Vec.push v (replay.Part.Given a v1 v3)
          ok (cont (iter1, v4, starts1))
        else
          let v1 ← alloc.vec.Vec.push v (replay.Part.Bytes bytes)
          ok (cont (iter1, v1, starts1))

/-- [moulin_majority_full::replay::kept_parts]: loop 2:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.kept_parts_loop1
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (quorum1 : quorum.Quorum)
  (held : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (replies : Slice link.Reply) (v : alloc.vec.Vec replay.Part)
  (formed : alloc.vec.Vec Bool) (starts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec replay.Part)
  := do
  loop
    (fun (iter1, v1, starts1) => replay.kept_parts_loop1.body fields quorum1
      held replies formed iter1 v1 starts1)
    (iter, v, starts)

/-- [moulin_majority_full::replay::kept_parts]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.kept_parts
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum)
  (held : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (replies : Slice link.Reply) :
  Result replay.Kept
  := do
  let i := Slice.len replies
  let i1 := Slice.len replies
  let v := alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec Std.U8)) i1
  let i2 := Slice.len replies
  let formed := alloc.vec.Vec.with_capacity Bool i2
  let i3 := Slice.len replies
  let (v1, formed1) ←
    replay.kept_parts_loop0 { start := 0#usize, «end» := i3 } fields quorum1
      replies v formed
  let i4 := Slice.len replies
  let starts ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i4
  let i5 := Slice.len fields
  let v2 ←
    replay.kept_parts_loop1 { start := 0#usize, «end» := i5 } fields quorum1
      held replies (alloc.vec.Vec.new replay.Part) formed1 starts
  ok { places := i, parts := v2, odd := v1 }

/-- [moulin_majority_full::replay::{impl core::default::Default for moulin_majority_full::replay::Kept}::default]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Kept.Insts.CoreDefaultDefault.default : Result replay.Kept := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default replay.Part
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Option (alloc.vec.Vec
      Std.U8))
  ok { places := (core.default.DefaultUsize.default), parts := v, odd := v1 }

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::received]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.received
  (self : replay.Log) (inbound : coordinator.Inbound) (told : Option Std.Usize)
  (replies : Slice link.Reply) :
  Result replay.Log
  := do
  let privates ← replay.Kept.Insts.CoreDefaultDefault.default
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq q.kind task.Kind.Packed
  let (inbound1, privates1) ←
    if b
    then
      let i := alloc.vec.Vec.len self.commons
      if i >= 2#usize
      then
        do
        let s := alloc.vec.Vec.deref self.fields
        let q1 ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
        let s1 := alloc.vec.Vec.deref inbound.held
        let privates2 ← replay.kept_parts s q1 s1 replies
        ok (inbound, privates2)
      else ok (inbound, privates)
    else ok (inbound, privates)
  let v ← alloc.vec.Vec.push self.privates privates1
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone inbound1.common
  let v1 ← alloc.vec.Vec.push self.commons a
  match told with
  | none => ok { self with commons := v1, privates := v }
  | some i =>
    let i1 := alloc.vec.Vec.len self.told
    if i1 < 2#usize
    then
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U8))) inbound1.held i
      let v3 ←
        alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
          core.clone.CloneU8) v2
      let v4 ← alloc.vec.Vec.push self.told v3
      ok { self with commons := v1, told := v4, privates := v }
    else ok { self with commons := v1, privates := v }

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::new]: loop body 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.new_loop0_loop0.body
  (v : alloc.vec.Vec replay.Kept) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp) 3#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Array (alloc.vec.Vec field.Fp) 3#usize)))) (alloc.vec.Vec (Option
    (Array (alloc.vec.Vec field.Fp) 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some p =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice replay.Kept) v
        «at»
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice replay.Part)
        k.parts p
    match p1 with
    | replay.Part.Bytes _ =>
      let parts1 ← alloc.vec.Vec.push parts none
      ok (cont (iter1, parts1))
    | replay.Part.Given gives disclosures held =>
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global gives
      let s := alloc.vec.Vec.deref disclosures
      let s1 := alloc.vec.Vec.deref held
      let (a, _) ← packed.given.given_sides g s s1
      let parts1 ← alloc.vec.Vec.push parts (some a)
      ok (cont (iter1, parts1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::new]: loop 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec replay.Kept)
  («at» : Std.Usize)
  (parts : alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp) 3#usize))) :
  Result (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp) 3#usize)))
  := do
  loop
    (fun (iter1, parts1) => replay.Inquiry.new_loop0_loop0.body v «at» iter1
      parts1)
    (iter, parts)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::new]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.new_loop0.body
  (v : alloc.vec.Vec replay.Kept) (iter : core.ops.range.Range Std.Usize)
  (given : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp) 3#usize)))))
    (alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
    3#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done given)
  | some «at» =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice replay.Kept) v
        «at»
    let i := alloc.vec.Vec.len k.parts
    let parts ←
      replay.Inquiry.new_loop0_loop0 { start := 0#usize, «end» := i } v «at»
        (alloc.vec.Vec.new (Option (Array (alloc.vec.Vec field.Fp) 3#usize)))
    let given1 ← alloc.vec.Vec.push given parts
    ok (cont (iter1, given1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::new]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.new_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec replay.Kept)
  (given : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
    3#usize))))
  := do
  loop
    (fun (iter1, given1) => replay.Inquiry.new_loop0.body v iter1 given1)
    (iter, given)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::new]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.new (log : replay.Log) : Result replay.Inquiry := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global log.quorum
  let parties ← quorum.Quorum.len q
  let i := alloc.vec.Vec.len log.privates
  let given :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (Option (Array (alloc.vec.Vec
      field.Fp) 3#usize))) i
  let i1 := alloc.vec.Vec.len log.privates
  let given1 ←
    replay.Inquiry.new_loop0 { start := 0#usize, «end» := i1 } log.privates
      given
  let v ← alloc.vec.from_elem core.clone.CloneBool false parties
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) parties
  let f ← coordinator.nothing
  ok { log, given := given1, answered := v, disclosures := v1, found := f }

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::seeds]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.seeds
  (self : replay.Log) (place : Std.Usize) : Result Std.Usize := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let i ← lift (UScalar.cast .Usize self.task.attempts)
  let i1 ← audit.seeds_of q place i
  link.RUN_KEY * i1

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::length]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.length
  (self : replay.Log) (place : Std.Usize) : Result Std.Usize := do
  let i ← replay.Log.seeds self place
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let v ← quorum.Quorum.partners q place
  let i1 := alloc.vec.Vec.len v
  let i2 ← link.RUN_KEY * i1
  i + i2

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::take]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.take
  (self : replay.Inquiry) (place : Std.Usize) (answer : Slice Std.U8) :
  Result ((core.result.Result Unit End) × replay.Inquiry)
  := do
  let i := alloc.vec.Vec.len self.answered
  if place >= i
  then ok (core.result.Result.Err End.NoRun, self)
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.answered place
    if b
    then ok (core.result.Result.Err End.NoRun, self)
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.answered place
      let i1 := Slice.len answer
      let i2 ← replay.Log.length self.log place
      if i1 = i2
      then
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 answer
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.disclosures place
        let v1 := index_mut_back true
        let v2 := index_mut_back1 v
        ok (core.result.Result.Ok (),
          { self with answered := v1, disclosures := v2 })
      else
        let q ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.log.quorum
        let f ← coordinator.blame q place answer self.found
        let v := index_mut_back true
        ok (core.result.Result.Ok (), { self with answered := v, found := f })

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::private_of]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.private_of_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) («at» : Std.Usize) (place : Std.Usize)
  (v1 : alloc.vec.Vec replay.Part) (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some p =>
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice replay.Part)
        v1 p
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option (Array (alloc.vec.Vec field.Fp) 3#usize)))) v «at»
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option (Array
        (alloc.vec.Vec field.Fp) 3#usize))) v2 p
    match p1 with
    | replay.Part.Bytes bytes =>
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) bytes place
      let s := alloc.vec.Vec.deref v3
      let private1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «private» s
      ok (cont (iter1, private1))
    | replay.Part.Given gives _ _ =>
      match o1 with
      | none => ok (cont (iter1, «private»))
      | some sides =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global gives
        let v3 ← packed.given.given_part g sides place
        let s := alloc.vec.Vec.deref v3
        let private1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «private» s
        ok (cont (iter1, private1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::private_of]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.private_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) («at» : Std.Usize) (place : Std.Usize)
  (v1 : alloc.vec.Vec replay.Part) («private» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, private1) => replay.Inquiry.private_of_loop.body v «at» place
      v1 iter1 private1)
    (iter, «private»)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::private_of]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.private_of
  (self : replay.Inquiry) («at» : Std.Usize) (place : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let kept ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice replay.Kept)
      self.log.privates «at»
  if place >= kept.places
  then ok none
  else
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) kept.odd place
    match o with
    | none =>
      let i := alloc.vec.Vec.len kept.parts
      let «private» ←
        replay.Inquiry.private_of_loop { start := 0#usize, «end» := i }
          self.given «at» place kept.parts (alloc.vec.Vec.new Std.U8)
      ok (some «private»)
    | some odd =>
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 odd
      ok (some v)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::next]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.next
  (self : replay.Inquiry) (party : replay.Waiting) (place : Std.Usize)
  (round : Std.Usize) :
  Result (replay.Replayed × replay.Waiting)
  := do
  let («private», v) :=
    core.mem.replace party.private (alloc.vec.Vec.new Std.U8)
  let i ← round - 2#usize
  let o ← replay.Inquiry.private_of self i place
  let private1 ← match o with
                 | none => ok «private»
                 | some kept => ok kept
  let i1 ← round - 2#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc
      (alloc.vec.Vec Std.U8))) self.log.commons i1
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  let i2 ← round - 1#usize
  let (r, r1) ←
    coordinator.channel.Replay.run party.steps (some (some
      { common := a1, «private» := private1, round := i2 }))
  match r with
  | core.result.Result.Ok s =>
    match s with
    | link.line.Stand.Waiting message =>
      let i3 ← round - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Option (Array Std.U8 64#usize)))) self.log.sent i3
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (Array Std.U8 64#usize))) v1 place
      match message with
      | none =>
        match o1 with
        | none =>
          ok (replay.Replayed.Met (alloc.vec.Vec.new Std.U8),
            { steps := r1, «private» := v })
        | some _ =>
          ok (replay.Replayed.Differs, { steps := r1, «private» := v })
      | some message1 =>
        match o1 with
        | none => ok (replay.Replayed.Differs, { steps := r1, «private» := v })
        | some sent =>
          let s1 := alloc.vec.Vec.deref message1
          let a2 ← hash.hash_long (Rust.toStr "message") s1
          let b ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a2 sent
          if b
          then
            ok (replay.Replayed.Met message1, { steps := r1, «private» := v })
          else ok (replay.Replayed.Differs, { steps := r1, «private» := v })
    | link.line.Stand.Done _ =>
      ok (replay.Replayed.Ended, { steps := r1, «private» := v })
  | core.result.Result.Err _ =>
    ok (replay.Replayed.Ended, { steps := r1, «private» := v })

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::follow]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.follow_loop.body
  (self : replay.Inquiry) (place : Std.Usize) (last : Std.Usize)
  (party : replay.Waiting) (round : Std.Usize) :
  Result (ControlFlow (replay.Waiting × Std.Usize) (Option Std.Usize))
  := do
  if round <= last
  then
    let (r, party1) ← replay.Inquiry.next self party place round
    match r with
    | replay.Replayed.Met _ =>
      let round1 ← round + 1#usize
      ok (cont (party1, round1))
    | replay.Replayed.Differs => ok (done (some round))
    | replay.Replayed.Ended => ok (done none)
  else ok (done none)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::follow]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.follow_loop
  (self : replay.Inquiry) (party : replay.Waiting) (place : Std.Usize)
  (last : Std.Usize) (round : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (party1, round1) => replay.Inquiry.follow_loop.body self place last
      party1 round1)
    (party, round)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::follow]:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[reducible]
def _root_.moulin_majority_full.replay.Inquiry.follow
  (self : replay.Inquiry) (party : replay.Waiting) (place : Std.Usize)
  (last : Std.Usize) :
  Result (Option Std.Usize)
  := do
  replay.Inquiry.follow_loop self party place last 3#usize

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::First}::note]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.First.note
  (self : replay.First) (place : Std.Usize) (differs : Option Std.Usize) :
  Result replay.First
  := do
  match differs with
  | none => ok self
  | some round =>
    let v ←
      if round < self.round
      then ok (alloc.vec.Vec.new Std.Usize)
      else ok self.places
    if round <= self.round
    then let v1 ← alloc.vec.Vec.push v place
         ok { round, places := v1 }
    else ok { self with places := v }

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::First}::new]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.First.new (inquiry : replay.Inquiry) : Result replay.First := do
  let i := alloc.vec.Vec.len inquiry.log.sent
  ok { round := i, places := (alloc.vec.Vec.new Std.Usize) }

/-- [moulin_majority_full::replay::{impl moulin_majority_full::replay::Sides for moulin_majority_full::replay::InTurn}::follow]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow_loop.body
  (inquiry : replay.Inquiry) (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec (Option replay.Waiting)) (first : replay.First) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option replay.Waiting)) × replay.First) replay.First)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some place =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        replay.Waiting)) parties place
    let (o2, o3) := core.option.Option.take o1
    match o2 with
    | none =>
      let parties1 := index_mut_back o3
      ok (cont (iter1, parties1, first))
    | some party =>
      let differs ← replay.Inquiry.follow inquiry party place first.round
      let first1 ← replay.First.note first place differs
      let parties1 := index_mut_back o3
      ok (cont (iter1, parties1, first1))

/-- [moulin_majority_full::replay::{impl moulin_majority_full::replay::Sides for moulin_majority_full::replay::InTurn}::follow]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow_loop
  (iter : core.ops.range.Range Std.Usize) (inquiry : replay.Inquiry)
  (parties : alloc.vec.Vec (Option replay.Waiting)) (first : replay.First) :
  Result replay.First
  := do
  loop
    (fun (iter1, parties1, first1) =>
      replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow_loop.body
      inquiry iter1 parties1 first1)
    (iter, parties, first)

/-- [moulin_majority_full::replay::{impl moulin_majority_full::replay::Sides for moulin_majority_full::replay::InTurn}::follow]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow
  (self : replay.InTurn) (inquiry : replay.Inquiry)
  (parties : alloc.vec.Vec (Option replay.Waiting)) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let first ← replay.First.new inquiry
  let i := alloc.vec.Vec.len parties
  let first1 ←
    replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow_loop
      { start := 0#usize, «end» := i } inquiry parties first
  ok first1.places

/-- Trait implementation: [moulin_majority_full::replay::{impl moulin_majority_full::replay::Sides for moulin_majority_full::replay::InTurn}]
    Source: 'moulin/majority-full/src/replay.rs' -/
@[reducible]
def _root_.moulin_majority_full.replay.InTurn.Insts.Moulin_majority_fullReplaySides : replay.Sides
  replay.InTurn := {
  follow := replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow
}

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::nonce]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.nonce
  (self : replay.Log) (place : Std.Usize) : Result (Slice Std.U8) := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc
      (alloc.vec.Vec Std.U8))) self.commons 0#usize
  let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let i ← 64#usize * place
  let i1 ← 64#usize * place
  let i2 ← i1 + 64#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i, «end» := i2 }

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::start]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.start_loop.body
  (v : alloc.vec.Vec wire.Field) (iter : core.ops.range.Range Std.Usize)
  (deals : Option (alloc.sync.Arc packed.deal.PackedDeals)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.sync.Arc packed.deal.PackedDeals))) (Option (alloc.sync.Arc
    packed.deal.PackedDeals)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done deals)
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
      | wire.Route.Told => ok false
      | wire.Route.Kept => ok false
      | wire.Route.Added => ok false
      | wire.Route.Spread _ => ok false
      | wire.Route.Pack => ok true
      | wire.Route.Give => ok false
    if b
    then
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          v i
      let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global f1.packing
      let deals1 ←
        core.option.Option.Insts.CoreCloneClone.clone
          (alloc.sync.Arc.Insts.CoreCloneClone packed.deal.PackedDeals
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone) p.deals
      ok (cont (iter1, deals1))
    else ok (cont (iter1, deals))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::start]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.start_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (deals : Option (alloc.sync.Arc packed.deal.PackedDeals)) :
  Result (Option (alloc.sync.Arc packed.deal.PackedDeals))
  := do
  loop
    (fun (iter1, deals1) => replay.Inquiry.start_loop.body v iter1 deals1)
    (iter, deals)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::start]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.start
  (self : replay.Inquiry) (place : Std.Usize) :
  Result coordinator.channel.Replay
  := do
  let disclosure ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.disclosures place
  let i ← replay.Log.seeds self.log place
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      disclosure { «end» := i }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let seeds ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← replay.Log.seeds self.log place
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      disclosure { start := i1 }
  let keys ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 ← replay.Log.nonce self.log place
  let nonce ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  let i2 := alloc.vec.Vec.len self.log.deal
  let deals ←
    replay.Inquiry.start_loop { start := 0#usize, «end» := i2 } self.log.deal
      none
  let t ← task.Task.Insts.CoreCloneClone.clone self.log.task
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.log.quorum
  let steps ←
    coordinator.channel.Replay.new t a self.log.params place nonce seeds keys
      deals
  let (_, steps1) ← coordinator.channel.Replay.run steps none
  ok steps1

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::replay]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.replay_loop0.body
  (l : replay.Log)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v1 : alloc.vec.Vec Bool)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding)
  (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec (Option replay.Waiting)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option replay.Waiting))) (alloc.vec.Vec (Option replay.Waiting)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some place =>
    let r ←
      replay.Inquiry.start
        { log := l, given := v, answered := v1, disclosures := v2, found := f }
        place
    let parties1 ←
      alloc.vec.Vec.push parties (some
        ({ steps := r, «private» := (alloc.vec.Vec.new Std.U8) } :
        replay.Waiting))
    ok (cont (iter1, parties1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::replay]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.replay_loop0
  (iter : core.ops.range.Range Std.Usize) (l : replay.Log)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v1 : alloc.vec.Vec Bool)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding)
  (parties : alloc.vec.Vec (Option replay.Waiting)) :
  Result (alloc.vec.Vec (Option replay.Waiting))
  := do
  loop
    (fun (iter1, parties1) => replay.Inquiry.replay_loop0.body l v v1 v2 f
      iter1 parties1)
    (iter, parties)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::replay]: loop body 2:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.replay_loop1_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec (Option replay.Waiting))
  (strings : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option replay.Waiting)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (alloc.vec.Vec (Option replay.Waiting)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some place =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        replay.Waiting)) parties place
    let (o2, o3) := core.option.Option.take o1
    let party ← core.option.Option.expect o2 (Rust.toStr "each party waits")
    let (v, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) strings place
    let (v1, v2) := core.mem.replace v (alloc.vec.Vec.new Std.U8)
    let parties1 := index_mut_back o3
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        replay.Waiting)) parties1 place
    let parties2 := index_mut_back2 (some { party with «private» := v1 })
    let strings1 := index_mut_back1 v2
    ok (cont (iter1, parties2, strings1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::replay]: loop 2:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.replay_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec (Option replay.Waiting))
  (strings : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Option replay.Waiting))
  := do
  loop
    (fun (iter1, parties1, strings1) => replay.Inquiry.replay_loop1_loop0.body
      iter1 parties1 strings1)
    (iter, parties, strings)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::replay]: loop body 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.replay_loop1.body
  {S : Type} (SidesInst : replay.Sides S) (t : task.Task)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding) (sides : S)
  (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec (Option replay.Waiting)) (deal : coordinator.Round)
  (differ : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option replay.Waiting)) × coordinator.Round × (alloc.vec.Vec Std.Usize))
    (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let b ← alloc.vec.Vec.is_empty Global differ
    if b
    then
      let strings ← coordinator.Round.strings deal
      let i1 := alloc.vec.Vec.len parties
      let parties1 ←
        replay.Inquiry.replay_loop1_loop0 { start := 0#usize, «end» := i1 }
          parties strings
      let differ1 ←
        SidesInst.follow sides
          {
            log :=
              {
                task := t,
                quorum := a,
                params := i,
                sent := v,
                commons := v1,
                deal := v2,
                told := v3,
                privates := v4,
                fields := v5
              },
            given := v6,
            answered := v7,
            disclosures := v8,
            found := f
          } parties1
      ok (done differ1)
    else ok (done differ)
  | some place =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        replay.Waiting)) parties place
    let (o2, o3) := core.option.Option.take o1
    let party ← core.option.Option.expect o2 (Rust.toStr "each party waits")
    let (r, party1) ←
      replay.Inquiry.next
        {
          log :=
            {
              task := t,
              quorum := a,
              params := i,
              sent := v,
              commons := v1,
              deal := v2,
              told := v3,
              privates := v4,
              fields := v5
            },
          given := v6,
          answered := v7,
          disclosures := v8,
          found := f
        } party place 2#usize
    match r with
    | replay.Replayed.Met message =>
      let s := alloc.vec.Vec.deref message
      let (r1, deal1) ← coordinator.Round.take deal place s
      let b ← core.result.Result.is_ok r1
      massert b
      let parties1 := index_mut_back o3
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          replay.Waiting)) parties1 place
      let parties2 := index_mut_back1 (some party1)
      ok (cont (iter1, parties2, deal1, differ))
    | replay.Replayed.Differs =>
      let differ1 ← alloc.vec.Vec.push differ place
      let parties1 := index_mut_back o3
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          replay.Waiting)) parties1 place
      let parties2 := index_mut_back1 (some party1)
      ok (cont (iter1, parties2, deal, differ1))
    | replay.Replayed.Ended => ok (done (alloc.vec.Vec.new Std.Usize))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::replay]: loop 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.replay_loop1
  {S : Type} (SidesInst : replay.Sides S)
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding) (sides : S)
  (parties : alloc.vec.Vec (Option replay.Waiting)) (deal : coordinator.Round)
  (differ : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, parties1, deal1, differ1) => replay.Inquiry.replay_loop1.body
      SidesInst t a i v v1 v2 v3 v4 v5 v6 v7 v8 f sides iter1 parties1 deal1
      differ1)
    (iter, parties, deal, differ)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::replay]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.replay
  {S : Type} (SidesInst : replay.Sides S) (self : replay.Inquiry) (sides : S) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.disclosures
  let parties ←
    replay.Inquiry.replay_loop0 { start := 0#usize, «end» := i } self.log
      self.given self.answered self.disclosures self.found (alloc.vec.Vec.new
      (Option replay.Waiting))
  let v ←
    alloc.vec.CloneVec.clone wire.Field.Insts.CoreCloneClone self.log.deal
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.log.quorum
  let deal ←
    coordinator.Round.new v (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) a
  let i1 := alloc.vec.Vec.len parties
  replay.Inquiry.replay_loop1 SidesInst { start := 0#usize, «end» := i1 }
    self.log.task self.log.quorum self.log.params self.log.sent
    self.log.commons self.log.deal self.log.told self.log.privates
    self.log.fields self.given self.answered self.disclosures self.found sides
    parties deal (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::end]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Log.end_loop.body
  (t : task.Task) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (i1 : Std.Usize) (j : Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    if i2 = j
    then
      let i3 ←
        replay.Log.seeds
          {
            task := t,
            quorum := a,
            params := i,
            sent := v,
            commons := v1,
            deal := v2,
            told := v3,
            privates := v4,
            fields := v5
          } i1
      let i4 ← link.RUN_KEY * k
      let i5 ← i3 + i4
      ok (done (some i5))
    else ok (cont iter1)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::end]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Log.end_loop
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (i1 : Std.Usize) (j : Std.Usize) (partners : alloc.vec.Vec Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => replay.Log.end_loop.body t a i v v1 v2 v3 v4 v5 i1 j partners
      iter1)
    iter

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::end]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.end
  (self : replay.Log) (i : Std.Usize) (j : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let partners ← quorum.Quorum.partners q i
  let i1 := alloc.vec.Vec.len partners
  replay.Log.end_loop { start := 0#usize, «end» := i1 } self.task self.quorum
    self.params self.sent self.commons self.deal self.told self.privates
    self.fields i j partners

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::unequal]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.unequal
  (self : replay.Inquiry) (i : Std.Usize) (j : Std.Usize) : Result Bool := do
  let o ← replay.Log.end self.log i j
  let o1 ← replay.Log.end self.log j i
  match o with
  | none => match o1 with
            | none => ok false
            | some _ => ok true
  | some a =>
    match o1 with
    | none => ok true
    | some b =>
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.disclosures i
      let i1 ← a + link.RUN_KEY
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := a, «end» := i1 }
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.disclosures j
      let i2 ← b + link.RUN_KEY
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := b, «end» := i2 }
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::pairs]: loop body 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.pairs_loop0_loop0.body
  (t : task.Task) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding)
  (quorum1 : quorum.Quorum) (i1 : Std.Usize)
  (partners : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some k =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    if i1 < j
    then
      let b ←
        replay.Inquiry.unequal
          {
            log :=
              {
                task := t,
                quorum := a,
                params := i,
                sent := v,
                commons := v1,
                deal := v2,
                told := v3,
                privates := v4,
                fields := v5
              },
            given := v6,
            answered := v7,
            disclosures := v8,
            found := f
          } i1 j
      if b
      then
        let i2 ← quorum.Quorum.point quorum1 i1
        let i3 ← quorum.Quorum.point quorum1 j
        let pairs1 ← alloc.vec.Vec.push pairs (i2, i3)
        ok (cont (iter1, pairs1))
      else ok (cont (iter1, pairs))
    else ok (cont (iter1, pairs))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::pairs]: loop 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.pairs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding)
  (quorum1 : quorum.Quorum) (pairs : alloc.vec.Vec (Std.U8 × Std.U8))
  (i1 : Std.Usize) (partners : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, pairs1) => replay.Inquiry.pairs_loop0_loop0.body t a i v v1 v2
      v3 v4 v5 v6 v7 v8 f quorum1 i1 partners iter1 pairs1)
    (iter, pairs)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::pairs]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.pairs_loop0.body
  (t : task.Task) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding)
  (quorum1 : quorum.Quorum) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i1 =>
    let partners ← quorum.Quorum.partners quorum1 i1
    let i2 := alloc.vec.Vec.len partners
    let pairs1 ←
      replay.Inquiry.pairs_loop0_loop0 { start := 0#usize, «end» := i2 } t a i
        v v1 v2 v3 v4 v5 v6 v7 v8 f quorum1 pairs i1 partners
    ok (cont (iter1, pairs1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::pairs]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.pairs_loop0
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
  3#usize)))) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : plan.Finding)
  (quorum1 : quorum.Quorum) (pairs : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, pairs1) => replay.Inquiry.pairs_loop0.body t a i v v1 v2 v3 v4
      v5 v6 v7 v8 f quorum1 iter1 pairs1)
    (iter, pairs)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::pairs]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.pairs
  (self : replay.Inquiry) : Result (alloc.vec.Vec (Std.U8 × Std.U8)) := do
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.log.quorum
  let i := alloc.vec.Vec.len self.disclosures
  replay.Inquiry.pairs_loop0 { start := 0#usize, «end» := i } self.log.task
    self.log.quorum self.log.params self.log.sent self.log.commons
    self.log.deal self.log.told self.log.privates self.log.fields self.given
    self.answered self.disclosures self.found quorum1 (alloc.vec.Vec.new
    (Std.U8 × Std.U8))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::whole]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.whole_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some place =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v place
    let b ← alloc.vec.Vec.is_empty Global v1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::whole]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.whole_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  loop
    (fun iter1 => replay.Inquiry.whole_loop.body v iter1)
    iter

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::whole]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.whole (self : replay.Inquiry) : Result Bool := do
  let i := alloc.vec.Vec.len self.disclosures
  replay.Inquiry.whole_loop { start := 0#usize, «end» := i } self.disclosures

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::meets]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Log.meets_loop.body
  (t : task.Task) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (place : Std.Usize) (disclosure : Slice Std.U8) (party : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (hashes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hashes)
  | some c =>
    let i1 ← link.RUN_KEY * c
    let i2 ← c + 1#usize
    let i3 ← link.RUN_KEY * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) disclosure { start := i1, «end» := i3 }
    let s1 ←
      replay.Log.nonce
        {
          task := t,
          quorum := a,
          params := i,
          sent := v,
          commons := v1,
          deal := v2,
          told := v3,
          privates := v4,
          fields := v5
        } place
    let a1 ← audit.seed_hash s s1 party c
    let s2 ← lift (Array.to_slice a1)
    let hashes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hashes s2
    ok (cont (iter1, hashes1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::meets]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Log.meets_loop
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize))))
  (v1 : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec wire.Field)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec replay.Kept) (v5 : alloc.vec.Vec wire.Field)
  (place : Std.Usize) (disclosure : Slice Std.U8) (party : Std.U16)
  (hashes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, hashes1) => replay.Log.meets_loop.body t a i v v1 v2 v3 v4 v5
      place disclosure party iter1 hashes1)
    (iter, hashes)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Log}::meets]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Log.meets
  (self : replay.Log) (place : Std.Usize) (disclosure : Slice Std.U8) :
  Result Bool
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let party ← quorum.Quorum.number q place
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc
      (alloc.vec.Vec Std.U8))) self.commons 0#usize
  let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let s := alloc.vec.Vec.deref v
  let rid ← task.Task.rid self.task s
  let seeds ← replay.Log.seeds self place
  let i ← seeds / link.RUN_KEY
  let hashes ←
    replay.Log.meets_loop { start := 0#usize, «end» := i } self.task
      self.quorum self.params self.sent self.commons self.deal self.told
      self.privates self.fields place disclosure party (alloc.vec.Vec.new
      Std.U8)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
      hashes ()
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (alloc.vec.Vec Std.U8))) self.told 0#usize
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) v1 place
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v2
      ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
  if b
  then
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) disclosure
        { start := seeds }
    let v3 ← link.key_hashes rid q1 place s3
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v3
        ()
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U8))) self.told 1#usize
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v4 place
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v5
        ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s4 s5
  else ok false

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::finding]: loop body 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.finding_loop0.body
  (l : replay.Log) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some place =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v place
    let s := alloc.vec.Vec.deref v1
    let b ← replay.Log.meets l place s
    if b
    then ok (cont (iter1, places))
    else
      let places1 ← alloc.vec.Vec.push places place
      ok (cont (iter1, places1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::finding]: loop 0:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.finding_loop0
  (iter : core.ops.range.Range Std.Usize) (l : replay.Log)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (places : alloc.vec.Vec Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => replay.Inquiry.finding_loop0.body l v iter1
      places1)
    (iter, places)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::finding]: loop body 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.replay.Inquiry.finding_loop1.body
  (l : replay.Log) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cheaters : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cheaters)
  | some k =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global l.quorum
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places k
    let i1 ← quorum.Quorum.point q i
    let cheaters1 ← alloc.vec.Vec.push cheaters i1
    ok (cont (iter1, cheaters1))

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::finding]: loop 1:
    Source: 'moulin/majority-full/src/replay.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.replay.Inquiry.finding_loop1
  (iter : core.ops.range.Range Std.Usize) (l : replay.Log)
  (places : alloc.vec.Vec Std.Usize) (cheaters : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, cheaters1) => replay.Inquiry.finding_loop1.body l places iter1
      cheaters1)
    (iter, cheaters)

/-- [moulin_majority_full::replay::{moulin_majority_full::replay::Inquiry}::finding]:
    Source: 'moulin/majority-full/src/replay.rs' -/
def _root_.moulin_majority_full.replay.Inquiry.finding
  {S : Type} (SidesInst : replay.Sides S) (self : replay.Inquiry) (sides : S) :
  Result plan.Finding
  := do
  let b ← replay.Inquiry.whole self
  if b
  then
    let i := alloc.vec.Vec.len self.disclosures
    let places ←
      replay.Inquiry.finding_loop0 { start := 0#usize, «end» := i } self.log
        self.disclosures (alloc.vec.Vec.new Std.Usize)
    let pairs ← replay.Inquiry.pairs self
    let b1 ← alloc.vec.Vec.is_empty Global places
    let places1 ←
      if b1
      then
        do
        let b2 ← alloc.vec.Vec.is_empty Global pairs
        if b2
        then replay.Inquiry.replay SidesInst self sides
        else ok places
      else ok places
    let i1 := alloc.vec.Vec.len places1
    let cheaters ←
      replay.Inquiry.finding_loop1 { start := 0#usize, «end» := i1 } 
        self.log places1 (alloc.vec.Vec.new Std.U8)
    ok
      { cheaters, pairs, silent := (alloc.vec.Vec.new Std.U8), misfit := none }
  else ok self.found

/-- Trait implementation: [moulin_majority_full::replay::{impl core::default::Default for moulin_majority_full::replay::Kept}]
    Source: 'moulin/majority-full/src/replay.rs' -/
@[reducible]
def _root_.moulin_majority_full.replay.Kept.Insts.CoreDefaultDefault : core.default.Default replay.Kept
  := {
  default := replay.Kept.Insts.CoreDefaultDefault.default
}

end moulin_majority_full
