-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::check::layout::SPREAD]
    Source: 'large-engine/src/check/layout.rs' -/
@[global_simps, irreducible] def _root_.large_engine.check.layout.SPREAD : Std.Usize := 1024#usize

/-- [large_engine::check::layout::{impl core::clone::Clone for large_engine::check::layout::Layout}::clone]:
    Source: 'large-engine/src/check/layout.rs' -/
def _root_.large_engine.check.layout.Layout.Insts.CoreCloneClone.clone
  (self : check.layout.Layout) : Result check.layout.Layout := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.width)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.stars)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.stay)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.each)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.blocks
  ok { width := i, stars := i1, stay := i2, each := i3, blocks := v }

/-- Trait implementation: [large_engine::check::layout::{impl core::clone::Clone for large_engine::check::layout::Layout}]
    Source: 'large-engine/src/check/layout.rs' -/
@[reducible]
def _root_.large_engine.check.layout.Layout.Insts.CoreCloneClone : core.clone.Clone
  check.layout.Layout := {
  clone := check.layout.Layout.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::check::layout::{impl core::marker::StructuralPartialEq for large_engine::check::layout::Layout}]
    Source: 'large-engine/src/check/layout.rs' -/
@[reducible]
def _root_.large_engine.check.layout.Layout.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq check.layout.Layout := {
}

/-- [large_engine::check::layout::{impl core::cmp::PartialEq<large_engine::check::layout::Layout> for large_engine::check::layout::Layout}::eq]:
    Source: 'large-engine/src/check/layout.rs' -/
def _root_.large_engine.check.layout.Layout.Insts.CoreCmpPartialEqLayout.eq
  (self : check.layout.Layout) (other : check.layout.Layout) :
  Result Bool
  := do
  if self.width = other.width
  then
    if self.stars = other.stars
    then
      if self.stay = other.stay
      then
        if self.each = other.each
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
            self.blocks other.blocks
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::check::layout::{impl core::cmp::PartialEq<large_engine::check::layout::Layout> for large_engine::check::layout::Layout}]
    Source: 'large-engine/src/check/layout.rs' -/
@[reducible]
impl_def check.layout.Layout.Insts.CoreCmpPartialEqLayout : core.cmp.PartialEq
  check.layout.Layout check.layout.Layout := {
  eq := check.layout.Layout.Insts.CoreCmpPartialEqLayout.eq
  ne := core.cmp.PartialEq.ne.trait_default
    check.layout.Layout.Insts.CoreCmpPartialEqLayout
}

/-- [large_engine::check::layout::{impl core::cmp::Eq for large_engine::check::layout::Layout}::assert_fields_are_eq]:
    Source: 'large-engine/src/check/layout.rs' -/
def _root_.large_engine.check.layout.Layout.Insts.CoreCmpEq.assert_fields_are_eq
  (self : check.layout.Layout) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::check::layout::{impl core::cmp::Eq for large_engine::check::layout::Layout}]
    Source: 'large-engine/src/check/layout.rs' -/
@[reducible]
def _root_.large_engine.check.layout.Layout.Insts.CoreCmpEq : core.cmp.Eq check.layout.Layout := {
  partialEqInst := check.layout.Layout.Insts.CoreCmpPartialEqLayout
  assert_fields_are_eq :=
    check.layout.Layout.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::check::layout::least]: loop body 0:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.layout.least_loop0.body
  (n : Std.Usize) (levels : Std.Usize) (reach : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (Std.Usize × Std.Usize))
  := do
  if reach < n
  then
    let levels1 ← levels + 1#usize
    let reach1 ← 8#usize * reach
    ok (cont (levels1, reach1))
  else ok (done (levels, reach))

/-- [large_engine::check::layout::least]: loop 0:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop]
def _root_.large_engine.check.layout.least_loop0
  (n : Std.Usize) (levels : Std.Usize) (reach : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (levels1, reach1) => check.layout.least_loop0.body n levels1 reach1)
    (levels, reach)

/-- [large_engine::check::layout::least]: loop body 2:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.layout.least_loop1_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (reach : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (again : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.Usize) × Bool) (Std.Usize × (alloc.vec.Vec Std.Usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reach, out, again))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) out
        i
    if i1 > 2#usize
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          out i
      let i3 ← reach / i2
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          out i
      let i5 ← i4 - 1#usize
      let i6 ← i3 * i5
      if i6 >= n
      then
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            out i
        let i8 ← reach / i7
        let i9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            out i
        let i10 ← i9 - 1#usize
        let reach1 ← i8 * i10
        let (i11, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) out i
        let i12 ← i11 - 1#usize
        let out1 := index_mut_back i12
        ok (cont (iter1, reach1, out1, true))
      else ok (cont (iter1, reach, out, again))
    else ok (cont (iter1, reach, out, again))

/-- [large_engine::check::layout::least]: loop 2:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop]
def _root_.large_engine.check.layout.least_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (reach : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (again : Bool) :
  Result (Std.Usize × (alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, reach1, out1, again1) => check.layout.least_loop1_loop0.body n
      iter1 reach1 out1 again1)
    (iter, reach, out, again)

/-- [large_engine::check::layout::least]: loop body 1:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.layout.least_loop1.body
  (n : Std.Usize) (levels : Std.Usize) (reach : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (again : Bool) :
  Result (ControlFlow (Std.Usize × (alloc.vec.Vec Std.Usize) × Bool)
    (alloc.vec.Vec Std.Usize))
  := do
  if again
  then
    let (reach1, out1, again1) ←
      check.layout.least_loop1_loop0 { start := 0#usize, «end» := levels } n
        reach out false
    ok (cont (reach1, out1, again1))
  else ok (done out)

/-- [large_engine::check::layout::least]: loop 1:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop]
def _root_.large_engine.check.layout.least_loop1
  (n : Std.Usize) (levels : Std.Usize) (reach : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (again : Bool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (reach1, out1, again1) => check.layout.least_loop1.body n levels
      reach1 out1 again1)
    (reach, out, again)

/-- [large_engine::check::layout::least]:
    Source: 'large-engine/src/check/layout.rs' -/
def _root_.large_engine.check.layout.least (n : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let (levels, reach) ← check.layout.least_loop0 n 0#usize 1#usize
  let out ← alloc.vec.from_elem core.clone.CloneUsize 8#usize levels
  check.layout.least_loop1 n levels reach out true

/-- [large_engine::check::layout::{large_engine::check::layout::Layout}::of]: loop body 0:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.layout.Layout.of_loop.body
  (v : alloc.vec.Vec program.Step) (ring : base.Ring)
  (iter : core.ops.range.Range Std.Usize) (groups1 : Std.Usize)
  (width : Std.Usize) (stars : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × Std.Usize) (Std.Usize × Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (groups1, width, stars))
  | some i =>
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let lift1 : Bool ←
      match step.kind with
      | program.Kind.Gate _ => ok false
      | program.Kind.Lift _ _ _ _ _ _ => ok true
      | program.Kind.Values _ _ => ok false
    let r ← if lift1
            then ok base.Ring.Bit
            else ok step.ring
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring r
    let (stars1, products) ←
      if b
      then
        do
        let i1 := alloc.vec.Vec.len step.form.products
        let products1 ← 0#usize + i1
        let i2 ←
          match step.form.star with
          | none => ok stars
          | some star => do
                         let i3 ← step.count * star.runs
                         stars + i3
        ok (i2, products1)
      else ok (stars, 0#usize)
    let products1 ←
      if lift1
      then
        do
        let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring step.ring
        if b1
        then products + 2#usize
        else ok products
      else ok products
    if products1 > 0#usize
    then
      let i1 ← base.Ring.degree ring
      let i2 ← core.num.Usize.div_ceil step.count i1
      let i3 ← products1 * i2
      let groups2 ← groups1 + i3
      let i4 ← base.Ring.degree ring
      let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize step.count i4
      let width1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize width i5
      ok (cont (iter1, groups2, width1, stars1))
    else ok (cont (iter1, groups1, width, stars1))

/-- [large_engine::check::layout::{large_engine::check::layout::Layout}::of]: loop 0:
    Source: 'large-engine/src/check/layout.rs' -/
@[rust_loop]
def _root_.large_engine.check.layout.Layout.of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (ring : base.Ring) (groups1 : Std.Usize) (width : Std.Usize)
  (stars : Std.Usize) :
  Result (Std.Usize × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, groups2, width1, stars1) => check.layout.Layout.of_loop.body v
      ring iter1 groups2 width1 stars1)
    (iter, groups1, width, stars)

/-- [large_engine::check::layout::{large_engine::check::layout::Layout}::of]:
    Source: 'large-engine/src/check/layout.rs' -/
def _root_.large_engine.check.layout.Layout.of
  (plan : program.Plan) (ring : base.Ring) : Result check.layout.Layout := do
  let i := alloc.vec.Vec.len plan.steps
  let (groups1, width, stars) ←
    check.layout.Layout.of_loop { start := 0#usize, «end» := i } plan.steps
      ring 0#usize 0#usize 0#usize
  let i1 ← core.num.Usize.div_ceil groups1 8#usize
  let i2 ← i1 * width
  let i3 ← lift (UScalar.cast_fromBool .Usize (i2 > check.layout.SPREAD))
  let stay ← 1#usize + i3
  let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize groups1 stars
  let i5 ← i4 + 1#usize
  let i6 ← core.cmp.impls.OrdUsize.clamp i5 3#usize 8#usize
  let blocks ← alloc.vec.from_elem core.clone.CloneUsize i6 stay
  let i7 ←
    if stay = 2#usize
    then ok 64#usize
    else
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        blocks 0#usize
  let each ← core.num.Usize.div_ceil groups1 i7
  let i8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      blocks 0#usize
  let i9 ← core.num.Usize.div_ceil stars i8
  let left ← 1#usize + i9
  let (blocks1, left1) ←
    if stay = 2#usize
    then
      do
      let i10 ← 8#usize * each
      let i11 ← core.num.Usize.div_ceil groups1 i10
      let i12 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i11 2#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) blocks 1#usize
      let blocks2 := index_mut_back i12
      let i13 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          blocks2 1#usize
      let left2 ← core.num.Usize.div_ceil left i13
      ok (blocks2, left2)
    else ok (blocks, left)
  let i10 ← each * width
  let i11 ← left1 + i10
  let v ← check.layout.least i11
  let s := alloc.vec.Vec.deref v
  let blocks2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize blocks1 s
  ok { width, stars, stay, each, blocks := blocks2 }

end large_engine
