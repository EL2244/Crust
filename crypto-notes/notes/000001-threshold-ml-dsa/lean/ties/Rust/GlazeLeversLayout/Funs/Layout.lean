-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversLayout.Types
import Rust.GlazeLeversLayout.Funs.Claims
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::rounds]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.rounds (self : layout.Layout) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.asked)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::openings]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.openings
  (self : layout.Layout) (r : Std.Usize) : Result Std.Usize := do
  let i ← layout.Layout.rounds self
  let i1 ←
    if r < i
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.asked r
    else ok 1#usize
  self.per_block * i1

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::sources]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.sources (self : layout.Layout) : Result Std.Usize := do
  self.chain + self.index

/-- [glaze_lasting_levers::layout::CHAIN]
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.layout.CHAIN : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 4#usize, 23#usize ]

/-- [glaze_lasting_levers::layout::LINK]
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.layout.LINK : Std.Usize := 4#usize

/-- [glaze_lasting_levers::layout::NONE]
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.layout.NONE : Std.Usize := core.num.Usize.MAX

/-- [glaze_lasting_levers::layout::{impl core::clone::Clone for glaze_lasting_levers::layout::Layout}::clone]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.Insts.CoreCloneClone.clone
  (self : layout.Layout) : Result layout.Layout := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.per_block)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.blocks)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.groups)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.chain)
  let i4 ← lift (core.clone.impls.CloneUsize.clone self.index)
  let b ← lift (core.clone.impls.CloneBool.clone self.tree)
  let c ← class.Class.Insts.CoreCloneClone.clone self.class
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.asked
  let i5 ← lift (core.clone.impls.CloneUsize.clone self.masks)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.slots
  let i6 ← lift (core.clone.impls.CloneUsize.clone self.samples)
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.crosses
  let i7 ← lift (core.clone.impls.CloneUsize.clone self.last)
  ok
    {
      per_block := i,
      blocks := i1,
      groups := i2,
      chain := i3,
      index := i4,
      tree := b,
      «class» := c,
      asked := v,
      masks := i5,
      slots := v1,
      samples := i6,
      crosses := v2,
      last := i7
    }

/-- Trait implementation: [glaze_lasting_levers::layout::{impl core::clone::Clone for glaze_lasting_levers::layout::Layout}]
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.layout.Layout.Insts.CoreCloneClone : core.clone.Clone layout.Layout := {
  clone := layout.Layout.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::sevens]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.sevens (self : layout.Layout) : Result Std.Usize := do
  self.masks / 2#usize

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::coins]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.coins (self : layout.Layout) : Result Std.Usize := do
  self.per_block * self.blocks

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::squares]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.squares (self : layout.Layout) : Result Std.Usize := do
  let i ← layout.Layout.sources self
  i + self.masks

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::value]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.value
  (self : layout.Layout) (k : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  let i1 ← layout.Layout.squares self
  let i2 ← i1 + 1#usize
  let i3 ← k * i2
  i3 + i

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::values]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.values (self : layout.Layout) : Result Std.Usize := do
  let i ← layout.Layout.coins self
  let i1 ← claims.LANES * self.groups
  let i2 ← i + i1
  let i3 ← layout.LINK * self.blocks
  layout.Layout.value self i2 i3

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop body 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop0.body
  (taken : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (empty : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done empty)
  | some slot =>
    let b ← Slice.index_usize taken slot
    if b
    then ok (cont (iter1, empty))
    else let empty1 ← alloc.vec.Vec.push empty slot
         ok (cont (iter1, empty1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop0
  (iter : core.ops.range.Range Std.Usize) (taken : Slice Bool)
  (empty : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, empty1) => layout.Layout.fill_loop0.body taken iter1 empty1)
    (iter, empty)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop body 1:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop1.body
  (self : layout.Layout) (iter : core.ops.range.Range Std.Usize)
  (late : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done late)
  | some k =>
    let i ← layout.Layout.squares self
    let i1 ← layout.Layout.value self k i
    let late1 ← alloc.vec.Vec.push late i1
    ok (cont (iter1, late1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop 1:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop1
  (iter : core.ops.range.Range Std.Usize) (self : layout.Layout)
  (late : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, late1) => layout.Layout.fill_loop1.body self iter1 late1)
    (iter, late)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop body 2:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (late : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done late)
  | some x =>
    let i8 ←
      layout.Layout.coins
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        }
    let i9 ←
      layout.Layout.value
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } i8 x
    let late1 ← alloc.vec.Vec.push late i9
    ok (cont (iter1, late1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop 2:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (late : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, late1) => layout.Layout.fill_loop2.body i i1 i2 i3 i4 b c v i5
      v1 i6 v2 i7 iter1 late1)
    (iter, late)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop body 3:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop3.body
  (empty : alloc.vec.Vec Std.Usize) (late : alloc.vec.Vec Std.Usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let i ← «from» + x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        empty i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        late x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v i2
    let v1 := index_mut_back i1
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop 3:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (empty : alloc.vec.Vec Std.Usize) (late : alloc.vec.Vec Std.Usize)
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, v1) => layout.Layout.fill_loop3.body empty late «from» iter1
      v1)
    (iter, v)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop body 4:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop4.body
  (empty : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some value =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        value
    if i = layout.NONE
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          empty next
      let next1 ← next + 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) v value
      let v1 := index_mut_back i1
      ok (cont (iter1, v1, next1))
    else ok (cont (iter1, v, next))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]: loop 4:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fill_loop4
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (empty : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, v1, next1) => layout.Layout.fill_loop4.body empty iter1 v1
      next1)
    (iter, v, next)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fill]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.fill
  (self : layout.Layout) (taken : Slice Bool) : Result layout.Layout := do
  let i := Slice.len taken
  let empty ←
    layout.Layout.fill_loop0 { start := 0#usize, «end» := i } taken
      (alloc.vec.Vec.new Std.Usize)
  let i1 ← layout.Layout.coins self
  let late ←
    layout.Layout.fill_loop1 { start := 0#usize, «end» := i1 } self
      (alloc.vec.Vec.new Std.Usize)
  let i2 ← layout.LINK * self.blocks
  let late1 ←
    layout.Layout.fill_loop2 { start := 0#usize, «end» := i2 } self.per_block
      self.blocks self.groups self.chain self.index self.tree self.class
      self.asked self.masks self.slots self.samples self.crosses self.last late
  let i3 := alloc.vec.Vec.len empty
  let i4 := alloc.vec.Vec.len late1
  let «from» ← i3 - i4
  let i5 := alloc.vec.Vec.len late1
  let v ←
    layout.Layout.fill_loop3 { start := 0#usize, «end» := i5 } self.slots empty
      late1 «from»
  let i6 := alloc.vec.Vec.len v
  let v1 ←
    layout.Layout.fill_loop4 { start := 0#usize, «end» := i6 } v empty 0#usize
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) empty
      «from»
  let i8 ← i7 / glaze_lasting_samples.params.DEGREE
  ok { self with slots := v1, last := i8 }

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::units]: loop body 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.units_loop.body
  (half : Std.Usize) (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (Array Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let within ← if i < half
                 then ok i
                 else i - half
    if within = 1#usize
    then
      let i1 ← i - 1#usize
      let out1 ←
        alloc.vec.Vec.push out (Array.make 2#usize [ i1, 2#usize ] : Array
          Std.Usize 2#usize)
      ok (cont (iter1, b, out1))
    else
      if b
      then
        let i1 ← within % 2#usize
        if i1 = 1#usize
        then
          let i2 ← i - 1#usize
          let out1 ←
            alloc.vec.Vec.push out (Array.make 2#usize [ i2, 2#usize ] : Array
              Std.Usize 2#usize)
          ok (cont (iter1, true, out1))
        else ok (cont (iter1, true, out))
      else ok (cont (iter1, false, out))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::units]: loop 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.units_loop
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) (half : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, b1, out1) => layout.Layout.units_loop.body half iter1 b1 out1)
    (iter, b, out)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::units]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.units
  (self : layout.Layout) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  let i ← self.chain + 3#usize
  let i1 ← self.index - 3#usize
  let y ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         Array.make 2#usize [ i, i1 ],
         Array.make 2#usize [ self.chain, 3#usize ]
         ] : Array (Array Std.Usize 2#usize) 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let half ← core.num.Usize.div_ceil self.chain 2#usize
  layout.Layout.units_loop { start := 1#usize, «end» := self.chain } 
    self.tree ret half

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop body 2:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop0_loop0_loop0.body
  (first : Std.Usize) (four : Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let i ← 16#usize * four
    let i1 ← first + a
    let i2 ← 4#usize * i1
    let i3 ← i + i2
    let i4 ← i3 + first
    let i5 ← i4 + b
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v i5
    let v1 := index_mut_back 0#usize
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop 2:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (first : Std.Usize) (four : Std.Usize) (a : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, v1) => layout.Layout.fours_loop0_loop0_loop0.body first four a
      iter1 v1)
    (iter, v)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop body 1:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (k : Std.Usize)
  («at» : Std.Usize) (first : Std.Usize) (four : Std.Usize)
  (source : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool))
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, taken))
  | some a =>
    let i8 ← 4#usize * four
    let i9 ← i8 + first
    let i10 ← i9 + a
    let i11 ← glaze_lasting_samples.params.DEGREE * i10
    let i12 ← «at» % glaze_lasting_samples.params.DEGREE
    let slot ← i11 + i12
    let i13 ← source + a
    let value ←
      layout.Layout.value
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } k i13
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v1 value
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        taken slot
    let i14 ← a + 1#usize
    let taken1 := index_mut_back1 true
    let v3 := index_mut_back slot
    let v4 ←
      layout.Layout.fours_loop0_loop0_loop0 { start := i14, «end» := size } v2
        first four a
    ok (cont (iter1, v3, v4, taken1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop 1:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize) (taken : alloc.vec.Vec Bool)
  (k : Std.Usize) («at» : Std.Usize) (first : Std.Usize) (four : Std.Usize)
  (source : Std.Usize) (size : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, v3, v4, taken1) => layout.Layout.fours_loop0_loop0.body i i1
      i2 i3 i4 b c v i5 i6 i7 k «at» first four source size iter1 v3 v4 taken1)
    (iter, v1, v2, taken)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop body 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (units : alloc.vec.Vec (Array Std.Usize 2#usize)) (coins : Std.Usize)
  (pairs : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (taken : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool))
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, taken))
  | some x =>
    let i8 ← 2#usize * coins
    let (k, u, «at», first) ←
      if x < i8
      then do
           let i9 ← x % coins
           let i10 ← x / coins
           ok (i9, i10, x, 0#usize)
      else
        do
        let i9 ← 2#usize * coins
        let y ← x - i9
        let i10 ← y / pairs
        let i11 ← y % pairs
        let i12 ← 2#usize + i11
        let i13 ← 2#usize * coins
        let i14 ← y / 2#usize
        let i15 ← i13 + i14
        let i16 ← y % 2#usize
        let i17 ← 2#usize * i16
        ok (i10, i12, i15, i17)
    let four ← «at» / glaze_lasting_samples.params.DEGREE
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) units u
    let source ← Array.index_usize a 0#usize
    let size ← Array.index_usize a 1#usize
    let (v3, v4, taken1) ←
      layout.Layout.fours_loop0_loop0 { start := 0#usize, «end» := size } i i1
        i2 i3 i4 b c v i5 v1 i6 v2 i7 taken k «at» first four source size
    ok (cont (iter1, v3, v4, taken1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (units : alloc.vec.Vec (Array Std.Usize 2#usize)) (coins : Std.Usize)
  (taken : alloc.vec.Vec Bool) (pairs : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, v3, v4, taken1) => layout.Layout.fours_loop0.body i i1 i2 i3
      i4 b c v i5 i6 i7 units coins pairs iter1 v3 v4 taken1)
    (iter, v1, v2, taken)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop body 3:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v x
    if i != layout.NONE
    then
      let next1 ← next + 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) v x
      let v1 := index_mut_back next
      ok (cont (iter1, v1, next1))
    else ok (cont (iter1, v, next))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]: loop 3:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.fours_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, v1, next1) => layout.Layout.fours_loop1.body iter1 v1 next1)
    (iter, v, next)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::fours]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.fours
  (self : layout.Layout) (fours : Std.Usize) :
  Result ((alloc.vec.Vec Bool) × layout.Layout)
  := do
  let units ← layout.Layout.units self
  let coins ← layout.Layout.coins self
  let i ← glaze_lasting_samples.params.DEGREE * self.samples
  let taken ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 ← layout.Layout.values self
  let v ← alloc.vec.from_elem core.clone.CloneUsize layout.NONE i1
  let i2 ← 16#usize * fours
  let v1 ← alloc.vec.from_elem core.clone.CloneUsize layout.NONE i2
  let i3 := alloc.vec.Vec.len units
  let pairs ← i3 - 2#usize
  let i4 := alloc.vec.Vec.len units
  let i5 ← coins * i4
  let (v2, v3, taken1) ←
    layout.Layout.fours_loop0 { start := 0#usize, «end» := i5 } self.per_block
      self.blocks self.groups self.chain self.index self.tree self.class
      self.asked self.masks v self.samples v1 self.last units coins taken pairs
  let i6 := alloc.vec.Vec.len v3
  let v4 ←
    layout.Layout.fours_loop1 { start := 0#usize, «end» := i6 } v3 self.samples
  ok (taken1, { self with slots := v2, crosses := v4 })

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::new]: loop body 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.new_loop.body
  (asked : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (masks : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        asked r
    let masks1 ← masks + i
    ok (cont (iter1, masks1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::new]: loop 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (asked : alloc.vec.Vec Std.Usize)
  (masks : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, masks1) => layout.Layout.new_loop.body asked iter1 masks1)
    (iter, masks)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::new]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.new
  (per_block : Std.Usize) (blocks : Std.Usize) (groups : Std.Usize)
  (chain1 : Std.Usize) (comb : Std.Usize) (tree : Bool) (class1 : class.Class)
  :
  Result (Option layout.Layout)
  := do
  let c ← class.Class.constants class1
  let counts : Bool ←
    if 1#usize <= per_block
    then
      if per_block <= c.slots
      then
        if 1#usize <= blocks
        then do
             let i ← c.slots / per_block
             ok (blocks <= i)
        else ok false
      else ok false
    else ok false
  let i ← Array.index_usize layout.CHAIN 0#usize
  let sized : Bool ←
    if i <= chain1
    then
      do
      let i1 ← Array.index_usize layout.CHAIN 1#usize
      if chain1 <= i1
      then if comb = 128#usize
           then ok true
           else ok (comb = 64#usize)
      else ok false
    else ok false
  if counts
  then
    if sized
    then
      if groups < 1#usize
      then ok none
      else
        if groups > glaze_lasting_samples.params.MOST_GROUPS
        then ok none
        else
          let i1 ← core.num.Usize.ilog2 comb
          let index ← lift (UScalar.cast .Usize i1)
          let asked ← program.asked chain1 index tree
          let i2 := alloc.vec.Vec.len asked
          let masks ←
            layout.Layout.new_loop { start := 0#usize, «end» := i2 } asked
              0#usize
          let i3 ←
            layout.Layout.coins
              {
                per_block,
                blocks,
                groups,
                chain := chain1,
                index,
                tree,
                «class» := class1,
                asked,
                masks,
                slots := (alloc.vec.Vec.new Std.Usize),
                samples := 0#usize,
                crosses := (alloc.vec.Vec.new Std.Usize),
                last := 0#usize
              }
          let i4 ← 2#usize * i3
          let i5 ←
            layout.Layout.coins
              {
                per_block,
                blocks,
                groups,
                chain := chain1,
                index,
                tree,
                «class» := class1,
                asked,
                masks,
                slots := (alloc.vec.Vec.new Std.Usize),
                samples := 0#usize,
                crosses := (alloc.vec.Vec.new Std.Usize),
                last := 0#usize
              }
          let v ←
            layout.Layout.units
              {
                per_block,
                blocks,
                groups,
                chain := chain1,
                index,
                tree,
                «class» := class1,
                asked,
                masks,
                slots := (alloc.vec.Vec.new Std.Usize),
                samples := 0#usize,
                crosses := (alloc.vec.Vec.new Std.Usize),
                last := 0#usize
              }
          let i6 := alloc.vec.Vec.len v
          let i7 ← i6 - 2#usize
          let i8 ← i5 * i7
          let i9 ← core.num.Usize.div_ceil i8 2#usize
          let i10 ← i4 + i9
          let fours ←
            core.num.Usize.div_ceil i10 glaze_lasting_samples.params.DEGREE
          let i11 ←
            layout.Layout.values
              {
                per_block,
                blocks,
                groups,
                chain := chain1,
                index,
                tree,
                «class» := class1,
                asked,
                masks,
                slots := (alloc.vec.Vec.new Std.Usize),
                samples := 0#usize,
                crosses := (alloc.vec.Vec.new Std.Usize),
                last := 0#usize
              }
          let i12 ←
            core.num.Usize.div_ceil i11 glaze_lasting_samples.params.DEGREE
          let i13 ← 4#usize * fours
          let i14 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i12 i13
          let i15 ← glaze_lasting_samples.params.DEGREE * i14
          if i15 > c.slots
          then ok none
          else
            let i16 ←
              layout.Layout.sevens
                {
                  per_block,
                  blocks,
                  groups,
                  chain := chain1,
                  index,
                  tree,
                  «class» := class1,
                  asked,
                  masks,
                  slots := (alloc.vec.Vec.new Std.Usize),
                  samples := i14,
                  crosses := (alloc.vec.Vec.new Std.Usize),
                  last := 0#usize
                }
            let i17 ←
              layout.Layout.sources
                {
                  per_block,
                  blocks,
                  groups,
                  chain := chain1,
                  index,
                  tree,
                  «class» := class1,
                  asked,
                  masks,
                  slots := (alloc.vec.Vec.new Std.Usize),
                  samples := i14,
                  crosses := (alloc.vec.Vec.new Std.Usize),
                  last := 0#usize
                }
            if i16 > i17
            then ok none
            else
              let (taken, out) ←
                layout.Layout.fours
                  {
                    per_block,
                    blocks,
                    groups,
                    chain := chain1,
                    index,
                    tree,
                    «class» := class1,
                    asked,
                    masks,
                    slots := (alloc.vec.Vec.new Std.Usize),
                    samples := i14,
                    crosses := (alloc.vec.Vec.new Std.Usize),
                    last := 0#usize
                  } fours
              let s := alloc.vec.Vec.deref taken
              let out1 ← layout.Layout.fill out s
              ok (some out1)
    else ok none
  else ok none

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::masks]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.impl.masks (self : layout.Layout) : Result Std.Usize := do
  ok self.masks

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::source]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.source
  (self : layout.Layout) (k : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  let i1 ← layout.Layout.value self k i
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.slots i1

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::mask]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.mask
  (self : layout.Layout) (k : Std.Usize) (m : Std.Usize) :
  Result Std.Usize
  := do
  let i ← layout.Layout.sources self
  let i1 ← i + m
  layout.Layout.source self k i1

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::plain]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.plain
  (self : layout.Layout) (k : Std.Usize) : Result Std.Usize := do
  let i ← layout.Layout.squares self
  layout.Layout.source self k i

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::mu]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.mu
  (self : layout.Layout) (b : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← layout.Layout.coins self
  let i1 ← layout.LINK * b
  let i2 ← i1 + j
  layout.Layout.source self i i2

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::spare]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.spare
  (self : layout.Layout) (group : Std.Usize) (lane : Std.Usize) (i : Std.Usize)
  :
  Result Std.Usize
  := do
  let i1 ← layout.Layout.coins self
  let i2 ← claims.LANES * group
  let i3 ← i1 + i2
  let i4 ← i3 + lane
  let i5 ← layout.LINK * self.blocks
  let i6 ← i5 + i
  layout.Layout.source self i4 i6

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::spare_plain]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.spare_plain
  (self : layout.Layout) (group : Std.Usize) (lane : Std.Usize) :
  Result Std.Usize
  := do
  let i ← layout.Layout.squares self
  layout.Layout.spare self group lane i

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::cross]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.cross
  (self : layout.Layout) (k : Std.Usize) (s : Std.Usize) (t : Std.Usize) :
  Result Std.Usize
  := do
  let i ← layout.Layout.source self k s
  let a ← i / glaze_lasting_samples.params.DEGREE
  let i1 ← layout.Layout.source self k t
  let b ← i1 / glaze_lasting_samples.params.DEGREE
  let i2 ← 4#usize * a
  let i3 ← b % 4#usize
  let i4 ← i2 + i3
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.crosses i4
  let i6 ← glaze_lasting_samples.params.DEGREE * i5
  let i7 ← layout.Layout.source self k s
  let i8 ← i7 % glaze_lasting_samples.params.DEGREE
  i6 + i8

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::plan]: loop body 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.plan_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some j =>
    let products1 ←
      alloc.vec.Vec.push products (Array.make 2#usize [ j, j ] : Array
        Std.Usize 2#usize)
    ok (cont (iter1, products1))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::plan]: loop 0:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.plan_loop0
  (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, products1) => layout.Layout.plan_loop0.body iter1 products1)
    (iter, products)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::plan]: loop body 1:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.layout.Layout.plan_loop1.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v x
    if i != layout.NONE
    then
      let i1 ← x / 4#usize
      let i2 ← x / 16#usize
      let i3 ← i2 * 4#usize
      let i4 ← x % 4#usize
      let i5 ← i3 + i4
      let products1 ←
        alloc.vec.Vec.push products (Array.make 2#usize [ i1, i5 ] : Array
          Std.Usize 2#usize)
      ok (cont (iter1, products1))
    else ok (cont (iter1, products))

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::plan]: loop 1:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.layout.Layout.plan_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (products : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, products1) => layout.Layout.plan_loop1.body v iter1 products1)
    (iter, products)

/-- [glaze_lasting_levers::layout::{glaze_lasting_levers::layout::Layout}::plan]:
    Source: 'glaze/lasting-levers/src/layout.rs' -/
def _root_.glaze_lasting_levers.layout.Layout.plan (self : layout.Layout) : Result session.Plan := do
  let products ←
    layout.Layout.plan_loop0 { start := 0#usize, «end» := self.samples }
      (alloc.vec.Vec.new (Array Std.Usize 2#usize))
  let i := alloc.vec.Vec.len self.crosses
  let products1 ←
    layout.Layout.plan_loop1 { start := 0#usize, «end» := i } self.crosses
      products
  ok
    {
      «class» := self.class,
      samples := self.samples,
      products := products1,
      last := self.last,
      groups := self.groups
    }

end glaze_lasting_levers
