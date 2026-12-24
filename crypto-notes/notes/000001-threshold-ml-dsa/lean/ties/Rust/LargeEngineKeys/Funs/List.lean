-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.LargeEngineKeys.Funs.AllocSrcSlice
import Rust.LargeEngineKeys.Funs.CoreSrcBorrow
import Rust.Std.Extra.SliceEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::list::STACK]
    Source: 'large-engine/src/list.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.list.STACK : Result Std.Usize := 1#usize <<< 13#i32

/-- [large_engine::list::{impl core::clone::Clone for large_engine::list::Part}::clone]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.Part.Insts.CoreCloneClone.clone
  (self : list.Part) : Result list.Part := do
  ok self

/-- Trait implementation: [large_engine::list::{impl core::clone::Clone for large_engine::list::Part}]
    Source: 'large-engine/src/list.rs' -/
@[reducible]
def _root_.large_engine.list.Part.Insts.CoreCloneClone : core.clone.Clone list.Part := {
  clone := list.Part.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::list::{impl core::marker::Copy for large_engine::list::Part}]
    Source: 'large-engine/src/list.rs' -/
@[reducible]
def _root_.large_engine.list.Part.Insts.CoreMarkerCopy : core.marker.Copy list.Part := {
  cloneInst := list.Part.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::list::{impl core::marker::StructuralPartialEq for large_engine::list::Part}]
    Source: 'large-engine/src/list.rs' -/
@[reducible]
def _root_.large_engine.list.Part.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq list.Part := {
}

/-- [large_engine::list::{impl core::cmp::PartialEq<large_engine::list::Part> for large_engine::list::Part}::eq]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.Part.Insts.CoreCmpPartialEqPart.eq
  (self : list.Part) (other : list.Part) : Result Bool := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
  if b
  then
    if self.count = other.count
    then ok (self.degree = other.degree)
    else ok false
  else ok false

/-- Trait implementation: [large_engine::list::{impl core::cmp::PartialEq<large_engine::list::Part> for large_engine::list::Part}]
    Source: 'large-engine/src/list.rs' -/
@[reducible]
impl_def list.Part.Insts.CoreCmpPartialEqPart : core.cmp.PartialEq list.Part
  list.Part := {
  eq := list.Part.Insts.CoreCmpPartialEqPart.eq
  ne := core.cmp.PartialEq.ne.trait_default
    list.Part.Insts.CoreCmpPartialEqPart
}

/-- [large_engine::list::{impl core::cmp::Eq for large_engine::list::Part}::assert_fields_are_eq]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.Part.Insts.CoreCmpEq.assert_fields_are_eq
  (self : list.Part) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::list::{impl core::cmp::Eq for large_engine::list::Part}]
    Source: 'large-engine/src/list.rs' -/
@[reducible]
def _root_.large_engine.list.Part.Insts.CoreCmpEq : core.cmp.Eq list.Part := {
  partialEqInst := list.Part.Insts.CoreCmpPartialEqPart
  assert_fields_are_eq := list.Part.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::list::{large_engine::list::Part}::bytes]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.Part.bytes (self : list.Part) : Result Std.Usize := do
  let i ← base.Ring.planes self.ring
  let i1 ← base.Ring.bits self.ring
  base.Ring.bytes i self.count i1

/-- [large_engine::list::sizes]: loop body 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.sizes_loop.body
  (parts : Slice list.Part) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, i1))
  | some i2 =>
    let p ← Slice.index_usize parts i2
    let i3 ← list.Part.bytes p
    let i4 ← i + i3
    let p1 ← Slice.index_usize parts i2
    let i5 ← p1.degree + 1#usize
    let p2 ← Slice.index_usize parts i2
    let i6 ← list.Part.bytes p2
    let i7 ← i5 * i6
    let i8 ← i1 + i7
    ok (cont (iter1, i4, i8))

/-- [large_engine::list::sizes]: loop 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.sizes_loop
  (iter : core.ops.range.Range Std.Usize) (parts : Slice list.Part)
  (i : Std.Usize) (i1 : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, i2, i3) => list.sizes_loop.body parts iter1 i2 i3)
    (iter, i, i1)

/-- [large_engine::list::sizes]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.sizes (parts : Slice list.Part) : Result (Std.Usize × Std.Usize) := do
  let i := Slice.len parts
  list.sizes_loop { start := 0#usize, «end» := i } parts 0#usize 0#usize

/-- [large_engine::list::bytes]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.bytes
  (terms : points.Terms) (parts : Slice list.Part) :
  Result (Std.Usize × Std.Usize)
  := do
  let (i, _) ← list.sizes parts
  let i1 ← terms.n - 1#usize
  let i2 ← 32#usize * i1
  let i3 ← i + i2
  let (_, i4) ← list.sizes parts
  let i5 ← i4 + 32#usize
  ok (i3, i5)

/-- [large_engine::list::named]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.named (points1 : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ points1 ]))
  seed_engine.hash.digest (Rust.toStr "large-engine/points") s

/-- [large_engine::list::mac]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.mac
  (keys1 : keys.Keys) (view : Array Std.U8 64#usize)
  (p : (Std.Usize × Std.Usize)) (points1 : Array Std.U8 64#usize)
  (without : Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let («from», «to») := p
  let i ← rule.LIST_ENDS
  let b ← rule.off without i
  let (keys2, ends) ←
    if b
    then let ends1 := Array.repeat 2#usize 0#u8
         ok (keys1, ends1)
    else
      do
      let ends1 ← points.Terms.ends keys1.terms «from» «to»
      ok (keys1, ends1)
  let i1 ← «from» + «to»
  let i2 ← i1 - keys2.me
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) keys2.pairs i2
  let s ← lift (Array.to_slice view)
  let s1 ← lift (Array.to_slice ends)
  let s2 ← lift (Array.to_slice points1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.short a (Rust.toStr "large-engine/list") s3

/-- [large_engine::list::put]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.put
  (x : base.Data) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match x with
  | base.Data.None => ok out
  | base.Data.Bit x1 =>
    base.Planes.encode base.Bit.Insts.Large_engineBaseBaseU64 x1 out 1#usize
  | base.Data.Small x1 =>
    base.Planes.encode base.Small.Insts.Large_engineBaseBaseU32 x1 out 17#usize
  | base.Data.Wide x1 =>
    base.Planes.encode base.Wide.Insts.Large_engineBaseBaseU64 x1 out 64#usize
  | base.Data.Q x1 =>
    base.Planes.encode base.Q.Insts.Large_engineBaseBaseU32 x1 out 23#usize
  | base.Data.Huge x1 =>
    base.Planes.encode base.Huge.Insts.Large_engineBaseBaseU128 x1 out
      104#usize

/-- [large_engine::list::room]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.room (x : base.Data) : Result Std.Usize := do
  match x with
  | base.Data.None => ok 0#usize
  | base.Data.Bit x1 => let i := alloc.vec.Vec.len x1.data
                        8#usize * i
  | base.Data.Small x1 => let i := alloc.vec.Vec.len x1.data
                          4#usize * i
  | base.Data.Wide x1 => let i := alloc.vec.Vec.len x1.data
                         8#usize * i
  | base.Data.Q x1 => let i := alloc.vec.Vec.len x1.data
                      4#usize * i
  | base.Data.Huge x1 => let i := alloc.vec.Vec.len x1.data
                         16#usize * i

/-- [large_engine::list::shown]: loop body 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.shown_loop.body
  (own : Slice base.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let d ← Slice.index_usize own i
    let i1 ← list.room d
    let part := alloc.vec.Vec.with_capacity Std.U8 i1
    let d1 ← Slice.index_usize own i
    let part1 ← list.put d1 part
    let s := alloc.vec.Vec.deref part1
    ct.open_slice core.marker.CopyU8 s
    let s1 := alloc.vec.Vec.deref part1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [large_engine::list::shown]: loop 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.shown_loop
  (iter : core.ops.range.Range Std.Usize) (own : Slice base.Data)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.shown_loop.body own iter1 out1)
    (iter, out)

/-- [large_engine::list::shown]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.shown (own : Slice base.Data) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len own
  list.shown_loop { start := 0#usize, «end» := i } own (alloc.vec.Vec.new
    Std.U8)

/-- [large_engine::list::send]: loop body 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.send_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (i4 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (view : Array Std.U8 64#usize)
  (without : Std.U64) (points1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v2 =>
    if v2 != i4
    then
      let a3 ←
        list.mac
          {
            terms := { n := i, f := i1, slots := i2, base := i3, numbers := a },
            me := i4,
            «name» := a1,
            holders := a2,
            pairs := v,
            groups := v1
          } view (i4, v2) points1 without
      let a4 ←
        ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a3
      let s ← lift (Array.to_slice a4)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::list::send]: loop 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.send_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (i4 : Std.Usize) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (view : Array Std.U8 64#usize)
  (without : Std.U64) (out : alloc.vec.Vec Std.U8)
  (points1 : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.send_loop.body i i1 i2 i3 a i4 a1 a2 v v1 view
      without points1 iter1 out1)
    (iter, out)

/-- [large_engine::list::send]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.send
  (keys1 : keys.Keys) (view : Array Std.U8 64#usize) (own : Slice base.Data)
  (without : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← list.shown own
  let s := alloc.vec.Vec.deref out
  let points1 ← list.named s
  list.send_loop { start := 0#usize, «end» := keys1.terms.n } keys1.terms.n
    keys1.terms.f keys1.terms.slots keys1.terms.base keys1.terms.numbers
    keys1.me keys1.name keys1.holders keys1.pairs keys1.groups view without out
    points1

/-- [large_engine::list::extend]: loop body 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.extend_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  («at» : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize)) × (alloc.vec.Vec (Array Std.U64 8#usize)))
    ((alloc.vec.Vec (Array Std.U64 8#usize)) × (alloc.vec.Vec (Array Std.U64
    8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (nodes, «at»))
  | some j =>
    if j < n
    then
      let a1 ←
        points.Terms.point baseHeldInst.BaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } j
      let nodes1 ← alloc.vec.Vec.push nodes a1
      ok (cont (iter1, nodes1, «at»))
    else
      let a1 ←
        points.Terms.point baseHeldInst.BaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } j
      let at1 ← alloc.vec.Vec.push «at» a1
      ok (cont (iter1, nodes, at1))

/-- [large_engine::list::extend]: loop 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.extend_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (n : Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  («at» : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result ((alloc.vec.Vec (Array Std.U64 8#usize)) × (alloc.vec.Vec (Array
    Std.U64 8#usize)))
  := do
  loop
    (fun (iter1, nodes1, at1) => list.extend_loop0.body baseHeldInst i i1 i2 i3
      a n iter1 nodes1 at1)
    (iter, nodes, «at»)

/-- [large_engine::list::extend]: loop body 1:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.extend_loop1.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some s =>
    let a1 ←
      points.Terms.slot baseHeldInst.BaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } s
    let at1 ← alloc.vec.Vec.push «at» a1
    ok (cont (iter1, at1))

/-- [large_engine::list::extend]: loop 1:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.extend_loop1
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) («at» : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, at1) => list.extend_loop1.body baseHeldInst i i1 i2 i3 a iter1
      at1)
    (iter, «at»)

/-- [large_engine::list::extend]: loop body 3:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.extend_loop2_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (i : Std.Usize) (w : Std.Usize) (n : Std.Usize)
  (bits : Std.Usize) (known : base.Planes B Clause0_Clause0_Word)
  (rest : base.Planes B Clause0_Clause0_Word) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let plane ←
      if j < n
      then
        do
        let i1 ← j * w
        let i2 ← i1 + c
        base.Planes.plane baseHeldInst.BaseInst known i2
      else
        do
        let i1 ← j - n
        let i2 ← i1 * w
        let i3 ← i2 + c
        base.Planes.plane baseHeldInst.BaseInst rest i3
    let (v, index_mut_back) ← Slice.index_mut_usize all j
    let v1 ← baseHeldInst.BaseInst.encode v plane i bits
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [large_engine::list::extend]: loop 3:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.extend_loop2_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (all : Slice (alloc.vec.Vec Std.U8)) (w : Std.Usize) (n : Std.Usize)
  (bits : Std.Usize) (known : base.Planes B Clause0_Clause0_Word)
  (rest : base.Planes B Clause0_Clause0_Word) (j : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => list.extend_loop2_loop0.body baseHeldInst i w n bits
      known rest j iter1 all1)
    (iter, all)

/-- [large_engine::list::extend]: loop body 2:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.extend_loop2.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (i : Std.Usize) (w : Std.Usize) (n : Std.Usize)
  (bits : Std.Usize) (known : base.Planes B Clause0_Clause0_Word)
  (rest : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let all1 ←
      list.extend_loop2_loop0 baseHeldInst { start := 0#usize, «end» := w } i
        all w n bits known rest j
    ok (cont (iter1, all1))

/-- [large_engine::list::extend]: loop 2:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.extend_loop2
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (all : Slice (alloc.vec.Vec Std.U8)) (w : Std.Usize) (n : Std.Usize)
  (bits : Std.Usize) (known : base.Planes B Clause0_Clause0_Word)
  (rest : base.Planes B Clause0_Clause0_Word) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => list.extend_loop2.body baseHeldInst i w n bits known
      rest iter1 all1)
    (iter, all)

/-- [large_engine::list::extend]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.extend
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (terms : points.Terms) (part : list.Part)
  (given : Slice Std.U8) (all : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result base.Data seed_engine.Abort) × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let w ← base.Ring.planes part.ring
  let n ← part.degree + 1#usize
  let bits ← base.Ring.bits part.ring
  let i ← n * w
  let r ← base.Planes.decode baseHeldInst.BaseInst given i part.count bits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let nodes := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) n
    let i1 ← terms.n + terms.slots
    let «at» := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) i1
    let (nodes1, at1) ←
      list.extend_loop0 baseHeldInst { start := 0#usize, «end» := terms.n }
        terms.n terms.f terms.slots terms.base terms.numbers n nodes «at»
    let at2 ←
      list.extend_loop1 baseHeldInst { start := 0#usize, «end» := terms.slots }
        terms.n terms.f terms.slots terms.base terms.numbers at1
    let s := alloc.vec.Vec.deref nodes1
    let s1 := alloc.vec.Vec.deref at2
    let m ← points.map baseHeldInst.BaseInst s s1
    let rest ← base.Matrix.times baseHeldInst.BaseInst m val
    let all1 ←
      list.extend_loop2 baseHeldInst { start := 0#usize, «end» := terms.n }
        part.count all w n bits val rest
    let i2 ← terms.slots * w
    let out ← base.Planes.new baseHeldInst.BaseInst i2 part.count
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.data)
    let i3 ← terms.n - n
    let i4 ← i3 * w
    let i5 ← base.Planes.words baseHeldInst.BaseInst rest
    let i6 ← i4 * i5
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Clause0_Clause0_Word) rest.data { start := i6 }
    let s4 ←
      core.slice.Slice.copy_from_slice
        baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s2
        s3
    let v := deref_mut_back s4
    let d ← baseHeldInst.hold { out with data := v }
    ok (core.result.Result.Ok d, all1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        base.Data (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, all)

/-- [large_engine::list::one]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.one
  (terms : points.Terms) (part : list.Part) (given : Slice Std.U8)
  («at» : Std.Usize) (all : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result base.Data seed_engine.Abort) × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let i ← part.degree + 1#usize
  let i1 ← list.Part.bytes part
  let len ← i * i1
  let i2 ← part.degree + terms.f
  if i2 >= terms.n
  then ok (core.result.Result.Err seed_engine.Abort.Order, all)
  else
    match part.ring with
    | base.Ring.Bit =>
      let i3 ← «at» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) given
          { start := «at», «end» := i3 }
      list.extend base.Bit.Insts.Large_engineBaseHeldU64 terms part s all
    | base.Ring.Small =>
      let i3 ← «at» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) given
          { start := «at», «end» := i3 }
      list.extend base.Small.Insts.Large_engineBaseHeldU32 terms part s all
    | base.Ring.Wide =>
      let i3 ← «at» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) given
          { start := «at», «end» := i3 }
      list.extend base.Wide.Insts.Large_engineBaseHeldU64 terms part s all
    | base.Ring.Q =>
      let i3 ← «at» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) given
          { start := «at», «end» := i3 }
      list.extend base.Q.Insts.Large_engineBaseHeldU32 terms part s all
    | base.Ring.Huge =>
      let i3 ← «at» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) given
          { start := «at», «end» := i3 }
      list.extend base.Huge.Insts.Large_engineBaseHeldU128 terms part s all

/-- [large_engine::list::open]: loop body 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.open_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (parts : Slice list.Part) (given : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec base.Data)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Data) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize × (Option
    seed_engine.Abort)) ((alloc.vec.Vec base.Data) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (Option seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, all, fault))
  | some i4 =>
    let b := core.option.Option.is_none fault
    if b
    then
      let p ← Slice.index_usize parts i4
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
      let (r, s1) ←
        list.one { n := i, f := i1, slots := i2, base := i3, numbers := a } p
          given «at» s
      let (out1, fault1) ←
        match r with
        | core.result.Result.Ok slots =>
          do
          let out2 ← alloc.vec.Vec.push out slots
          ok (out2, fault)
        | core.result.Result.Err why => ok (out, some why)
      let p1 ← Slice.index_usize parts i4
      let i5 ← p1.degree + 1#usize
      let p2 ← Slice.index_usize parts i4
      let i6 ← list.Part.bytes p2
      let i7 ← i5 * i6
      let at1 ← «at» + i7
      let all1 := deref_mut_back s1
      ok (cont (iter1, out1, all1, at1, fault1))
    else ok (cont (iter1, out, all, «at», fault))

/-- [large_engine::list::open]: loop 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.open_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (parts : Slice list.Part) (given : Slice Std.U8)
  (out : alloc.vec.Vec base.Data) (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec base.Data) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (Option seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, all1, at1, fault1) => list.open_loop.body i i1 i2 i3 a
      parts given iter1 out1 all1 at1 fault1)
    (iter, out, all, «at», fault)

/-- [large_engine::list::open]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.open
  (terms : points.Terms) (parts : Slice list.Part) (given : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec base.Data) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) seed_engine.Abort)
  := do
  let i := Slice.len parts
  let out := alloc.vec.Vec.with_capacity base.Data i
  let all ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) terms.n
  let i1 := Slice.len parts
  let (out1, all1, fault) ←
    list.open_loop { start := 0#usize, «end» := i1 } terms.n terms.f
      terms.slots terms.base terms.numbers parts given out all 0#usize none
  match fault with
  | none => ok (core.result.Result.Ok (out1, all1))
  | some why => ok (core.result.Result.Err why)

/-- [large_engine::list::relay]: loop body 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.relay_loop0.body
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.U8 256#usize) (parts : Slice list.Part)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize messages j
    let i3 := alloc.vec.Vec.len v
    let (i4, _) ←
      list.bytes { n, f := i, slots := i1, base := i2, numbers := a } parts
    ok (cont (iter1, good && (i3 = i4)))

/-- [large_engine::list::relay]: loop 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.relay_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.U8 256#usize)
  (parts : Slice list.Part) (messages : Slice (alloc.vec.Vec Std.U8))
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => list.relay_loop0.body n i i1 i2 a parts messages
      iter1 good1)
    (iter, good)

/-- [large_engine::list::relay]: loop body 2:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.relay_loop1_loop0.body
  (parts : Slice list.Part) (messages : Slice (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (given : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done given)
  | some j =>
    let v ← Slice.index_usize messages j
    let p ← Slice.index_usize parts i
    let i1 ← list.Part.bytes p
    let i2 ← «at» + i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i2 }
    let given1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 given s
    ok (cont (iter1, given1))

/-- [large_engine::list::relay]: loop 2:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.relay_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : Slice list.Part)
  (messages : Slice (alloc.vec.Vec Std.U8)) (given : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, given1) => list.relay_loop1_loop0.body parts messages «at» i
      iter1 given1)
    (iter, given)

/-- [large_engine::list::relay]: loop body 1:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.relay_loop1.body
  (n : Std.Usize) (parts : Slice list.Part)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (given : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done given)
  | some i =>
    let p ← Slice.index_usize parts i
    let i1 ← p.degree + 1#usize
    let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i1
    let given1 ←
      list.relay_loop1_loop0 { start := 0#usize, «end» := i2 } parts messages
        given «at» i
    let p1 ← Slice.index_usize parts i
    let i3 ← list.Part.bytes p1
    let at1 ← «at» + i3
    ok (cont (iter1, given1, at1))

/-- [large_engine::list::relay]: loop 1:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.relay_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (parts : Slice list.Part) (messages : Slice (alloc.vec.Vec Std.U8))
  (given : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, given1, at1) => list.relay_loop1.body n parts messages iter1
      given1 at1)
    (iter, given, «at»)

/-- [large_engine::list::relay]: loop body 5:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.relay_loop2_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize) (v : Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let v1 ← Slice.index_usize messages j
    let i ← lift (UScalar.cast_fromBool .Usize (v > j))
    let i1 ← v - i
    let i2 ← 32#usize * i1
    let i3 ← each + i2
    let i4 ← i3 + k
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i4
    let i6 ← Array.index_usize sum k
    let i7 ← lift (i6 ^^^ i5)
    let a ← Array.update sum k i7
    ok (cont (iter1, a))

/-- [large_engine::list::relay]: loop 5:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.relay_loop2_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize) (v : Std.Usize)
  (sum : Array Std.U8 32#usize) (j : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, sum1) => list.relay_loop2_loop0_loop0.body messages each v j
      iter1 sum1)
    (iter, sum)

/-- [large_engine::list::relay]: loop body 4:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.relay_loop2_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← if j = v
            then ok 0#usize
            else ok 32#usize
    let sum1 ←
      list.relay_loop2_loop0_loop0 { start := 0#usize, «end» := i } messages
        each v sum j
    ok (cont (iter1, sum1))

/-- [large_engine::list::relay]: loop 4:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.relay_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize) (v : Std.Usize)
  (sum : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, sum1) => list.relay_loop2_loop0.body messages each v iter1
      sum1)
    (iter, sum)

/-- [large_engine::list::relay]: loop body 3:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.relay_loop2.body
  (n : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize)
  (given : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let sum := Array.repeat 32#usize 0#u8
    let sum1 ←
      list.relay_loop2_loop0 { start := 0#usize, «end» := n } messages each v
        sum
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        given ()
    let s1 ← lift (Array.to_slice sum1)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let v1 ←
      alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
        core.clone.CloneU8 (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8))) s2
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [large_engine::list::relay]: loop 3:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.relay_loop2
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize)
  (given : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => list.relay_loop2.body n messages each given iter1
      out1)
    (iter, out)

/-- [large_engine::list::relay]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.relay
  (terms : points.Terms) (parts : Slice list.Part)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec base.Data)) seed_engine.Abort)
  := do
  let b ← points.Terms.valid terms
  if b
  then
    let (each, _) ← list.sizes parts
    let i := Slice.len messages
    let i1 := Slice.len messages
    let good ←
      list.relay_loop0 { start := 0#usize, «end» := i1 } terms.n terms.f
        terms.slots terms.base terms.numbers parts messages (i = terms.n)
    if good
    then
      let (_, i2) ← list.sizes parts
      let i3 ← i2 + 32#usize
      let given := alloc.vec.Vec.with_capacity Std.U8 i3
      let i4 := Slice.len parts
      let given1 ←
        list.relay_loop1 { start := 0#usize, «end» := i4 } terms.n parts
          messages given 0#usize
      let s := alloc.vec.Vec.deref given1
      let r ← list.open terms parts s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (slots, _) := val
        let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) terms.n
        let out1 ←
          list.relay_loop2 { start := 0#usize, «end» := terms.n } terms.n
            messages each given1 out
        ok (core.result.Result.Ok (out1, slots))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec base.Data))
          (core.convert.FromSame seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::list::test]: loop body 1:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.test_loop0_loop0.body
  (each : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize each k
    let i1 ← Array.index_usize sum k
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update sum k i2
    ok (cont (iter1, a))

/-- [large_engine::list::test]: loop 1:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 32#usize)
  (each : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, sum1) => list.test_loop0_loop0.body each iter1 sum1)
    (iter, sum)

/-- [large_engine::list::test]: loop body 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop_body]
def _root_.large_engine.list.test_loop0.body
  (terms : points.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (view : Array Std.U8 64#usize)
  (without : Std.U64) (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    if j != i
    then
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) all j
      let s := alloc.vec.Vec.deref v2
      let a2 ← list.named s
      let each ←
        list.mac
          {
            terms,
            me := i,
            «name» := a,
            holders := a1,
            pairs := v,
            groups := v1
          } view (j, i) a2 without
      let sum1 ←
        list.test_loop0_loop0 { start := 0#usize, «end» := 32#usize } sum each
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [large_engine::list::test]: loop 0:
    Source: 'large-engine/src/list.rs' -/
@[rust_loop]
def _root_.large_engine.list.test_loop0
  (iter : core.ops.range.Range Std.Usize) (terms : points.Terms)
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (view : Array Std.U8 64#usize)
  (without : Std.U64) (sum : Array Std.U8 32#usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, sum1) => list.test_loop0.body terms i a a1 v v1 view without
      all iter1 sum1)
    (iter, sum)

/-- [large_engine::list::test]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.test
  (keys1 : keys.Keys) (view : Array Std.U8 64#usize)
  (p : ((Slice list.Part) × (Slice base.Data))) (reply : Slice Std.U8)
  (without : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec base.Data) seed_engine.Abort)
  := do
  let (parts, own) := p
  let mine ← list.shown own
  let sum := Array.repeat 32#usize 0#u8
  let i := Slice.len reply
  let (_, i1) ← list.bytes keys1.terms parts
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i2 := Slice.len reply
    let i3 ← i2 - 32#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := i3 }
    let r ← list.open keys1.terms parts s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (slots, all) := val
      let sum1 ←
        list.test_loop0 { start := 0#usize, «end» := keys1.terms.n }
          keys1.terms keys1.me keys1.name keys1.holders keys1.pairs
          keys1.groups view without sum all
      let s1 := alloc.vec.Vec.deref mine
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) all keys1.me
      let s2 := alloc.vec.Vec.deref v
      let b ← seed_engine.hash.same s1 s2
      let stands : Bool ←
        if b
        then ok true
        else do
             let i4 ← rule.LIST_OWN
             rule.off without i4
      let s3 ← lift (Array.to_slice sum1)
      let i4 := Slice.len reply
      let i5 ← i4 - 32#usize
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := i5 }
      let b1 ← seed_engine.hash.same s3 s4
      let holds : Bool ←
        if b1
        then ok true
        else do
             let i6 ← rule.LIST_MACS
             rule.off without i6
      if stands
      then
        if holds
        then ok (core.result.Result.Ok slots)
        else ok (core.result.Result.Err seed_engine.Abort.Test)
      else ok (core.result.Result.Err seed_engine.Abort.Test)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec base.Data) (core.convert.FromSame seed_engine.Abort)
        residual

/-- [large_engine::list::take]:
    Source: 'large-engine/src/list.rs' -/
def _root_.large_engine.list.take
  (keys1 : keys.Keys) (view : Array Std.U8 64#usize)
  (p : ((Slice list.Part) × (Slice base.Data))) (reply : Slice Std.U8)
  (without : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec base.Data) seed_engine.Abort)
  := do
  list.test keys1 view p reply without

end large_engine
