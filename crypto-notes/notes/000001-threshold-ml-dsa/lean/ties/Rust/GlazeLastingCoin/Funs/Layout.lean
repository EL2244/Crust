-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingCoin.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::claims::LANES]
    Source: 'glaze/lasting/src/claims.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.claims.LANES : Std.Usize := 5#usize

/-- [glaze_lasting::claims::SEVEN]
    Source: 'glaze/lasting/src/claims.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.claims.SEVEN : Result moulin_core.field.Fp :=
  moulin_core.field.Fp.from_i64 7#i64

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::sevens]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.sevens (self : layout.Layout) : Result Std.Usize := do
  self.masks / 2#usize

/-- [glaze_lasting::claims::weight]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.weight
  (layout1 : layout.Layout) (i : Std.Usize) : Result moulin_core.field.Fp := do
  let i1 ← layout.Layout.sevens layout1
  if i < i1
  then claims.SEVEN
  else ok moulin_core.field.Fp.ONE

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::masks]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.impl.masks (self : layout.Layout) : Result Std.Usize := do
  ok self.masks

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::sources]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.sources (self : layout.Layout) : Result Std.Usize := do
  self.chain + self.index

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::squares]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.squares (self : layout.Layout) : Result Std.Usize := do
  let i ← layout.Layout.sources self
  i + self.masks

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::source]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.source
  (self : layout.Layout) (k : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  let i1 ← layout.Layout.squares self
  let i2 ← i1 + 1#usize
  let i3 ← k * i2
  i3 + i

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::coins]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.coins (self : layout.Layout) : Result Std.Usize := do
  self.per_block * self.blocks

/-- [glaze_lasting::layout::LINK]
    Source: 'glaze/lasting/src/layout.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.layout.LINK : Std.Usize := 4#usize

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::mu]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.mu
  (self : layout.Layout) (b : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← layout.Layout.coins self
  let i1 ← layout.LINK * b
  let i2 ← i1 + j
  layout.Layout.source self i i2

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::spare]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.spare
  (self : layout.Layout) (group : Std.Usize) (lane : Std.Usize) (i : Std.Usize)
  :
  Result Std.Usize
  := do
  let i1 ← claims.LANES * group
  let i2 ← i1 + lane
  let i3 ← layout.Layout.squares self
  let i4 ← i3 + 1#usize
  let i5 ← i2 * i4
  let i6 ← i5 + i
  layout.Layout.mu self self.blocks i6

/-- [glaze_lasting::layout::{impl core::clone::Clone for glaze_lasting::layout::Layout}::clone]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.Insts.CoreCloneClone.clone
  (self : layout.Layout) : Result layout.Layout := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.per_block)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.blocks)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.groups)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.chain)
  let i4 ← lift (core.clone.impls.CloneUsize.clone self.index)
  let b ← lift (core.clone.impls.CloneBool.clone self.tree)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.asked
  let i5 ← lift (core.clone.impls.CloneUsize.clone self.masks)
  ok
    {
      per_block := i,
      blocks := i1,
      groups := i2,
      chain := i3,
      index := i4,
      tree := b,
      asked := v,
      masks := i5
    }

/-- Trait implementation: [glaze_lasting::layout::{impl core::clone::Clone for glaze_lasting::layout::Layout}]
    Source: 'glaze/lasting/src/layout.rs' -/
@[reducible]
def _root_.glaze_lasting.layout.Layout.Insts.CoreCloneClone : core.clone.Clone layout.Layout := {
  clone := layout.Layout.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::used]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.used (self : layout.Layout) : Result Std.Usize := do
  layout.Layout.spare self self.groups 0#usize 0#usize

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::mask]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.mask
  (self : layout.Layout) (k : Std.Usize) (m : Std.Usize) :
  Result Std.Usize
  := do
  let i ← layout.Layout.sources self
  let i1 ← i + m
  layout.Layout.source self k i1

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::plain]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.plain
  (self : layout.Layout) (k : Std.Usize) : Result Std.Usize := do
  let i ← layout.Layout.squares self
  layout.Layout.source self k i

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::spare_plain]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.spare_plain
  (self : layout.Layout) (group : Std.Usize) (lane : Std.Usize) :
  Result Std.Usize
  := do
  let i ← layout.Layout.squares self
  layout.Layout.spare self group lane i

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::plan]: loop body 1:
    Source: 'glaze/lasting/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.layout.Layout.plan_loop0_loop0.body
  (self : layout.Layout) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (opened : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some i =>
    let i1 ← layout.Layout.source self k i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        opened i1
    let opened1 := index_mut_back true
    ok (cont (iter1, opened1))

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::plan]: loop 1:
    Source: 'glaze/lasting/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting.layout.Layout.plan_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : layout.Layout)
  (opened : alloc.vec.Vec Bool) (k : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, opened1) => layout.Layout.plan_loop0_loop0.body self k iter1
      opened1)
    (iter, opened)

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::plan]: loop body 0:
    Source: 'glaze/lasting/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.layout.Layout.plan_loop0.body
  (self : layout.Layout) (iter : core.ops.range.Range Std.Usize)
  (opened : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some k =>
    let i ← layout.Layout.sources self
    let opened1 ←
      layout.Layout.plan_loop0_loop0 { start := 0#usize, «end» := i } self
        opened k
    ok (cont (iter1, opened1))

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::plan]: loop 0:
    Source: 'glaze/lasting/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting.layout.Layout.plan_loop0
  (iter : core.ops.range.Range Std.Usize) (self : layout.Layout)
  (opened : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, opened1) => layout.Layout.plan_loop0.body self iter1 opened1)
    (iter, opened)

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::plan]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.plan
  (self : layout.Layout) (lanes1 : Std.Usize) : Result session.Plan := do
  let i ← layout.Layout.used self
  let i1 ← core.num.Usize.div_ceil i params.DEGREE
  let i2 ← i1 * params.DEGREE
  let opened ← alloc.vec.from_elem core.clone.CloneBool false i2
  let i3 ← layout.Layout.coins self
  let opened1 ←
    layout.Layout.plan_loop0 { start := 0#usize, «end» := i3 } self opened
  ok { opened := opened1, groups := self.groups, lanes := lanes1 }

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::rounds]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.rounds (self : layout.Layout) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.asked)

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::openings]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.openings
  (self : layout.Layout) (r : Std.Usize) : Result Std.Usize := do
  let i ← layout.Layout.rounds self
  if r >= i
  then layout.Layout.coins self
  else
    let i1 ← layout.Layout.coins self
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.asked r
    let i3 ← i1 * i2
    let i4 ← if r = 0#usize
             then claims.LANES * self.groups
             else ok 0#usize
    i3 + i4

end glaze_lasting
