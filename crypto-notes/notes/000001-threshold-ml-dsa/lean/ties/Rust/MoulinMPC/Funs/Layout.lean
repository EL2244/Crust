-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.CoreSrcOpsRange
import Rust.MoulinMPC.Funs.RingMod
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::ciphertexts]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.impl.ciphertexts
  (self : layout.Layout) : Result Std.Usize := do
  ok self.ciphertexts

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::pair]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.pair
  (self : layout.Layout) (p : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.Usize
    2#usize)) self.pairs p

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::pairs]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.impl.pairs (self : layout.Layout) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.pairs)

/-- [moulin_mpc::layout::SLOTS]
    Source: 'moulin/mpc/src/layout.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.layout.SLOTS : Std.Usize := ring.N

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::products]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.products
  (self : layout.Layout) : Result (core.ops.range.Range Std.Usize) := do
  let i ← layout.SLOTS * self.ciphertexts
  let i1 := alloc.vec.Vec.len self.pairs
  let i2 ← self.ciphertexts + i1
  let i3 ← layout.SLOTS * i2
  ok { start := i, «end» := i3 }

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::opened_in]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.opened_in
  (self : layout.Layout) (p : Std.Usize) :
  Result (Slice (core.ops.range.Range Std.Usize))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first p
  let i1 ← p + 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    (core.ops.range.Range Std.Usize)) self.shown { start := i, «end» := i2 }

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held]: loop body 1:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.layout.Layout.held_loop0_loop0.body
  (opened : Slice (core.ops.range.Range Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (core.ops.range.Range Std.Usize)) × Std.Usize) ((alloc.vec.Vec
    (core.ops.range.Range Std.Usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, «at»))
  | some r =>
    let r1 ← Slice.index_usize opened r
    let held1 ←
      alloc.vec.Vec.push held ({ start := «at», «end» := r1.start } :
        core.ops.range.Range Std.Usize)
    let r2 ← Slice.index_usize opened r
    ok (cont (iter1, held1, r2.end))

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held]: loop 1:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_mpc.layout.Layout.held_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize))
  (opened : Slice (core.ops.range.Range Std.Usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (core.ops.range.Range Std.Usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, held1, at1) => layout.Layout.held_loop0_loop0.body opened
      iter1 held1 at1)
    (iter, held, «at»)

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held]: loop body 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.layout.Layout.held_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (core.ops.range.Range Std.Usize))
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (place : Std.Usize) (parties1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (core.ops.range.Range Std.Usize))) (alloc.vec.Vec (core.ops.range.Range
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some p =>
    let i3 ← p % parties1
    if i3 = place
    then
      let opened ←
        layout.Layout.opened_in
          {
            ciphertexts := i,
            pairs := v,
            index := v1,
            shown := v2,
            before := v3,
            first := v4,
            tosses := i1,
            attempts := i2
          } p
      let i4 ← i + p
      let «at» ← layout.SLOTS * i4
      let i5 := Slice.len opened
      let (held1, at1) ←
        layout.Layout.held_loop0_loop0 { start := 0#usize, «end» := i5 } held
          opened «at»
      let i6 ← i + p
      let i7 ← i6 + 1#usize
      let i8 ← layout.SLOTS * i7
      let held2 ←
        alloc.vec.Vec.push held1 ({ start := at1, «end» := i8 } :
          core.ops.range.Range Std.Usize)
      ok (cont (iter1, held2))
    else ok (cont (iter1, held))

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held]: loop 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_mpc.layout.Layout.held_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (core.ops.range.Range Std.Usize))
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (place : Std.Usize) (parties1 : Std.Usize)
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize)) :
  Result (alloc.vec.Vec (core.ops.range.Range Std.Usize))
  := do
  loop
    (fun (iter1, held1) => layout.Layout.held_loop0.body i v v1 v2 v3 v4 i1 i2
      place parties1 iter1 held1)
    (iter, held)

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.held
  (self : layout.Layout) (place : Std.Usize) (parties1 : Std.Usize) :
  Result (alloc.vec.Vec (core.ops.range.Range Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.pairs
  layout.Layout.held_loop0 { start := 0#usize, «end» := i } self.ciphertexts
    self.pairs self.index self.shown self.before self.first self.tosses
    self.attempts place parties1 (alloc.vec.Vec.new (core.ops.range.Range
    Std.Usize))

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held_count]: loop body 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.layout.Layout.held_count_loop.body
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let i ← r1.end - r2.start
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held_count]: loop 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_mpc.layout.Layout.held_count_loop
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize)) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => layout.Layout.held_count_loop.body held iter1
      count1)
    (iter, count)

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::held_count]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.held_count
  (self : layout.Layout) (place : Std.Usize) (parties1 : Std.Usize) :
  Result Std.Usize
  := do
  let held ← layout.Layout.held self place parties1
  let i := alloc.vec.Vec.len held
  layout.Layout.held_count_loop { start := 0#usize, «end» := i } held 0#usize

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::shown_count]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.shown_count (self : layout.Layout) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.shown
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.before i

/-- [moulin_mpc::layout::{impl core::clone::Clone for moulin_mpc::layout::Layout}::clone]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.Insts.CoreCloneClone.clone
  (self : layout.Layout) : Result layout.Layout := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.ciphertexts)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 2#usize
      core.clone.CloneUsize) self.pairs
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.index
  let v2 ←
    alloc.vec.CloneVec.clone (core.ops.range.Range.Insts.CoreCloneClone
      core.clone.CloneUsize) self.shown
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.before
  let v4 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.first
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.tosses)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  ok
    {
      ciphertexts := i,
      pairs := v,
      index := v1,
      shown := v2,
      before := v3,
      first := v4,
      tosses := i1,
      attempts := i2
    }

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::fresh]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.fresh
  (self : layout.Layout) : Result (core.ops.range.Range Std.Usize) := do
  let i ← layout.SLOTS * self.ciphertexts
  ok { start := 0#usize, «end» := i }

/-- [moulin_mpc::layout::NO_PAIR]
    Source: 'moulin/mpc/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.layout.NO_PAIR : Std.Usize := core.num.Usize.MAX

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::product]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.product
  (self : layout.Layout) (a : Std.Usize) (b : Std.Usize) :
  Result Std.Usize
  := do
  let r ← layout.Layout.fresh self
  massert (a < r.end)
  let r1 ← layout.Layout.fresh self
  massert (b < r1.end)
  let i ← a / layout.SLOTS
  let i1 ← self.ciphertexts * i
  let i2 ← b / layout.SLOTS
  let i3 ← i1 + i2
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.index i3
  let i4 ← a % layout.SLOTS
  let i5 ← b % layout.SLOTS
  massert (i4 = i5)
  massert (p != layout.NO_PAIR)
  let i6 ← self.ciphertexts + p
  let i7 ← layout.SLOTS * i6
  let i8 ← a % layout.SLOTS
  i7 + i8

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::shown_index]: loop body 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.layout.Layout.shown_index_loop.body
  (v : alloc.vec.Vec (core.ops.range.Range Std.Usize)) (place : Std.Usize)
  (low : Std.Usize) (high : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if low < high
  then
    let i ← low + high
    let middle ← i / 2#usize
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) v middle
    if r.start <= place
    then let low1 ← middle + 1#usize
         ok (cont (low1, high))
    else ok (cont (low, middle))
  else ok (done low)

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::shown_index]: loop 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_mpc.layout.Layout.shown_index_loop
  (v : alloc.vec.Vec (core.ops.range.Range Std.Usize)) (place : Std.Usize)
  (low : Std.Usize) (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => layout.Layout.shown_index_loop.body v place low1
      high1)
    (low, high)

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::shown_index]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.shown_index
  (self : layout.Layout) (place : Std.Usize) : Result (Option Std.Usize) := do
  let i ← place / layout.SLOTS
  let p ← i - self.ciphertexts
  let low ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first p
  let i1 ← p + 1#usize
  let high ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first i1
  let low1 ← layout.Layout.shown_index_loop self.shown place low high
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first p
  if low1 > i2
  then
    let i3 ← low1 - 1#usize
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) self.shown i3
    if place < r.end
    then
      let i4 ← low1 - 1#usize
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.before i4
      let i6 ← i5 + place
      let i7 ← low1 - 1#usize
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (core.ops.range.Range Std.Usize)) self.shown i7
      let i8 ← i6 - r1.start
      ok (some i8)
    else ok none
  else ok none

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::square]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.square
  (self : layout.Layout) (place : Std.Usize) : Result Std.Usize := do
  layout.Layout.product self place place

/-- Trait implementation: [moulin_mpc::layout::{impl core::clone::Clone for moulin_mpc::layout::Layout}]
    Source: 'moulin/mpc/src/layout.rs' -/
@[reducible]
def _root_.moulin_mpc.layout.Layout.Insts.CoreCloneClone : core.clone.Clone layout.Layout := {
  clone := layout.Layout.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::layout::order_pairs]: loop body 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.layout.order_pairs_loop.body
  (ciphertexts : Std.Usize) (pairs : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (ordered : alloc.vec.Vec (Array Std.Usize 2#usize))
  (index : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ordered, index))
  | some p =>
    let a ← Slice.index_usize pairs p
    let a1 ← Array.index_usize a 0#usize
    let a2 ← Slice.index_usize pairs p
    let b ← Array.index_usize a2 1#usize
    massert (a1 < ciphertexts)
    massert (b < ciphertexts)
    let i ← ciphertexts * a1
    let i1 ← i + b
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        index i1
    massert (i2 = layout.NO_PAIR)
    let i3 ← ciphertexts * a1
    let i4 ← i3 + b
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        index i4
    let index1 := index_mut_back p
    let i5 ← ciphertexts * b
    let i6 ← i5 + a1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        index1 i6
    if a1 <= b
    then
      let ordered1 ←
        alloc.vec.Vec.push ordered (Array.make 2#usize [ a1, b ] : Array
          Std.Usize 2#usize)
      let index2 := index_mut_back1 p
      ok (cont (iter1, ordered1, index2))
    else
      let ordered1 ←
        alloc.vec.Vec.push ordered (Array.make 2#usize [ b, a1 ] : Array
          Std.Usize 2#usize)
      let index2 := index_mut_back1 p
      ok (cont (iter1, ordered1, index2))

/-- [moulin_mpc::layout::order_pairs]: loop 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_mpc.layout.order_pairs_loop
  (iter : core.ops.range.Range Std.Usize) (ciphertexts : Std.Usize)
  (pairs : Slice (Array Std.Usize 2#usize))
  (ordered : alloc.vec.Vec (Array Std.Usize 2#usize))
  (index : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, ordered1, index1) => layout.order_pairs_loop.body ciphertexts
      pairs iter1 ordered1 index1)
    (iter, ordered, index)

/-- [moulin_mpc::layout::order_pairs]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.order_pairs
  (ciphertexts : Std.Usize) (pairs : Slice (Array Std.Usize 2#usize)) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    Std.Usize))
  := do
  let i ← ciphertexts * ciphertexts
  let index ← alloc.vec.from_elem core.clone.CloneUsize layout.NO_PAIR i
  let i1 := Slice.len pairs
  layout.order_pairs_loop { start := 0#usize, «end» := i1 } ciphertexts pairs
    (alloc.vec.Vec.new (Array Std.Usize 2#usize)) index

/-- [moulin_mpc::layout::fill_to]: loop body 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.layout.fill_to_loop.body
  (len : Std.Usize) (value : Std.Usize) (list : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let i := alloc.vec.Vec.len list
  if i < len
  then let list1 ← alloc.vec.Vec.push list value
       ok (cont list1)
  else ok (done list)

/-- [moulin_mpc::layout::fill_to]: loop 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_mpc.layout.fill_to_loop
  (list : alloc.vec.Vec Std.Usize) (len : Std.Usize) (value : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun list1 => layout.fill_to_loop.body len value list1)
    list

/-- [moulin_mpc::layout::fill_to]:
    Source: 'moulin/mpc/src/layout.rs' -/
@[reducible]
def _root_.moulin_mpc.layout.fill_to
  (list : alloc.vec.Vec Std.Usize) (len : Std.Usize) (value : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  layout.fill_to_loop list len value

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::new]: loop body 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.layout.Layout.new_loop.body
  (ciphertexts : Std.Usize) (pairs : Slice (Array Std.Usize 2#usize))
  (opened : Slice (Std.Usize × (core.ops.range.Range Std.Usize)))
  (iter : core.ops.range.Range Std.Usize)
  (shown : alloc.vec.Vec (core.ops.range.Range Std.Usize))
  (before : alloc.vec.Vec Std.Usize) (first : alloc.vec.Vec Std.Usize)
  (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (core.ops.range.Range Std.Usize)) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize) ((alloc.vec.Vec
    (core.ops.range.Range Std.Usize)) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := Slice.len pairs
    let i1 ← i + 1#usize
    let i2 := Slice.len opened
    let first1 ← layout.fill_to first i1 i2
    ok (done (shown, before, first1))
  | some r =>
    let (p, _) ← Slice.index_usize opened r
    let (_, r1) ← Slice.index_usize opened r
    let (_, r2) ← Slice.index_usize opened r
    let i ← ciphertexts + p
    let base ← layout.SLOTS * i
    let a ← Slice.index_usize pairs p
    let i1 ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize pairs p
    let i2 ← Array.index_usize a1 1#usize
    massert (i1 = i2)
    massert (r1.start < r2.end)
    massert (r2.end <= layout.SLOTS)
    let i3 ← base + r1.start
    massert (last <= i3)
    let i4 ← p + 1#usize
    let first1 ← layout.fill_to first i4 r
    let i5 ← base + r1.start
    let i6 ← base + r2.end
    let shown1 ←
      alloc.vec.Vec.push shown ({ start := i5, «end» := i6 } :
        core.ops.range.Range Std.Usize)
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        before r
    let i8 ← i7 + r2.end
    let i9 ← i8 - r1.start
    let before1 ← alloc.vec.Vec.push before i9
    let last1 ← base + r2.end
    ok (cont (iter1, shown1, before1, first1, last1))

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::new]: loop 0:
    Source: 'moulin/mpc/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_mpc.layout.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (ciphertexts : Std.Usize)
  (pairs : Slice (Array Std.Usize 2#usize))
  (opened : Slice (Std.Usize × (core.ops.range.Range Std.Usize)))
  (shown : alloc.vec.Vec (core.ops.range.Range Std.Usize))
  (before : alloc.vec.Vec Std.Usize) (first : alloc.vec.Vec Std.Usize)
  (last : Std.Usize) :
  Result ((alloc.vec.Vec (core.ops.range.Range Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, shown1, before1, first1, last1) => layout.Layout.new_loop.body
      ciphertexts pairs opened iter1 shown1 before1 first1 last1)
    (iter, shown, before, first, last)

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::new]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.new
  (ciphertexts : Std.Usize) (pairs : Slice (Array Std.Usize 2#usize))
  (opened : Slice (Std.Usize × (core.ops.range.Range Std.Usize)))
  (tosses : Std.Usize) (attempts : Std.Usize) :
  Result layout.Layout
  := do
  let (ordered, index) ← layout.order_pairs ciphertexts pairs
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len opened
  let (v, v1, v2) ←
    layout.Layout.new_loop { start := 0#usize, «end» := i } ciphertexts pairs
      opened (alloc.vec.Vec.new (core.ops.range.Range Std.Usize)) ret
      (alloc.vec.Vec.new Std.Usize) 0#usize
  ok
    {
      ciphertexts,
      pairs := ordered,
      index,
      shown := v,
      before := v1,
      first := v2,
      tosses,
      attempts
    }

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::shown_ranges]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.shown_ranges
  (self : layout.Layout) :
  Result (Slice (core.ops.range.Range Std.Usize))
  := do
  ok (alloc.vec.Vec.deref self.shown)

/-- [moulin_mpc::layout::{moulin_mpc::layout::Layout}::shown]:
    Source: 'moulin/mpc/src/layout.rs' -/
def _root_.moulin_mpc.layout.Layout.impl.shown
  (self : layout.Layout) (place : Std.Usize) : Result Bool := do
  let o ← layout.Layout.shown_index self place
  ok (core.option.Option.is_some o)

end moulin_mpc
