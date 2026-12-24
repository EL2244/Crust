-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.PackedReveal
import Rust.MoulinMajorityFull.Funs.PackedRoots
import Rust.MoulinMajorityFull.Funs.PackedShape
import Rust.MoulinMajorityFull.Funs.PackedSlots
import Rust.MoulinMajorityFull.Funs.PackedUnits
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.PackedSlots
import Rust.MoulinMajorityFull.Types.Quorum
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::given::given_form]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.given_form_loop.body
  (shape : packed.shape.Shape) (party : Std.U8)
  (counts : Array Std.Usize 2#usize) (parties : Slice Std.U8)
  (signers : Slice Std.U8) (f : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize)) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize parties j
    if i = party
    then
      let i1 := Slice.len parties
      let i2 ← Array.index_usize counts 0#usize
      let i3 ← packed.shape.given_count i1 f j i2
      let (_, index_mut_back) ← Array.index_mut_usize out 0#usize
      let b ← packed.shape.Shape.keeps shape j
      if b
      then
        let i4 := Slice.len signers
        let i5 ← Array.index_usize counts 1#usize
        let i6 ← packed.shape.given_count i4 f j i5
        let out1 := index_mut_back i3
        let a ← Array.update out1 1#usize i6
        ok (cont (iter1, a))
      else let a := index_mut_back i3
           ok (cont (iter1, a))
    else ok (cont (iter1, out))

/-- [moulin_majority_full::packed::given::given_form]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.given_form_loop
  (iter : core.ops.range.Range Std.Usize) (shape : packed.shape.Shape)
  (party : Std.U8) (counts : Array Std.Usize 2#usize) (parties : Slice Std.U8)
  (signers : Slice Std.U8) (f : Std.Usize) (out : Array Std.Usize 2#usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, out1) => packed.given.given_form_loop.body shape party counts
      parties signers f iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::given::given_form]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.given_form
  (shape : packed.shape.Shape) (party : Std.U8)
  (counts : Array Std.Usize 2#usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let parties ← packed.shape.Shape.impl.parties shape
  let signers ← packed.shape.Shape.signers shape
  let f ← packed.shape.Shape.impl.f shape
  let out := Array.repeat 2#usize 0#usize
  let i := Slice.len parties
  packed.given.given_form_loop { start := 0#usize, «end» := i } shape party
    counts parties signers f out

/-- [moulin_majority_full::packed::given::given_at]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.given_at_loop0.body
  (parties : Slice Std.U8) (party : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some j =>
    let i ← Slice.index_usize parties j
    if i = party
    then ok (cont (iter1, j))
    else ok (cont (iter1, place))

/-- [moulin_majority_full::packed::given::given_at]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.given_at_loop0
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (party : Std.U8) (place : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, place1) => packed.given.given_at_loop0.body parties party
      iter1 place1)
    (iter, place)

/-- [moulin_majority_full::packed::given::given_at]: loop body 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.given_at_loop1.body
  (parties : Slice Std.U8) (f : Std.Usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i := Slice.len parties
    let b ← packed.shape.is_zero_party i f place g
    if b
    then ok (cont (iter1, out))
    else let out1 ← alloc.vec.Vec.push out g
         ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::given::given_at]: loop 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.given_at_loop1
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (f : Std.Usize) (out : alloc.vec.Vec Std.Usize) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => packed.given.given_at_loop1.body parties f place
      iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::given::given_at]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.given_at
  (parties : Slice Std.U8) (f : Std.Usize) (party : Std.U8) (count : Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let place := Slice.len parties
  let i := Slice.len parties
  let place1 ←
    packed.given.given_at_loop0 { start := 0#usize, «end» := i } parties party
      place
  let i1 := Slice.len parties
  if place1 < i1
  then
    packed.given.given_at_loop1 { start := 0#usize, «end» := count } parties f
      (alloc.vec.Vec.new Std.Usize) place1
  else ok (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority_full::packed::given::weight]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.weight_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F)
  (a : Std.Usize) (x : F) (iter : core.ops.range.Range Std.Usize) (above : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done above)
  | some b =>
    if b != a
    then
      let t ← Slice.index_usize points b
      let t1 ← fieldScalarInst.coreopsarithSubInst.sub x t
      let above1 ← fieldScalarInst.coreopsarithMulInst.mul above t1
      ok (cont (iter1, above1))
    else ok (cont (iter1, above))

/-- [moulin_majority_full::packed::given::weight]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.weight_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : Slice F) (a : Std.Usize)
  (x : F) (above : F) :
  Result F
  := do
  loop
    (fun (iter1, above1) => packed.given.weight_loop.body fieldScalarInst
      points a x iter1 above1)
    (iter, above)

/-- [moulin_majority_full::packed::given::weight]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.weight
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F)
  (below : Slice F) (a : Std.Usize) (x : F) :
  Result F
  := do
  let above ← Slice.index_usize below a
  let i := Slice.len points
  packed.given.weight_loop fieldScalarInst { start := 0#usize, «end» := i }
    points a x above

/-- [moulin_majority_full::packed::given::denominators]: loop body 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.denominators_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F)
  (a : Std.Usize) (iter : core.ops.range.Range Std.Usize) (below : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some b =>
    if b != a
    then
      let t ← Slice.index_usize points a
      let t1 ← Slice.index_usize points b
      let t2 ← fieldScalarInst.coreopsarithSubInst.sub t t1
      let below1 ← fieldScalarInst.coreopsarithMulInst.mul below t2
      ok (cont (iter1, below1))
    else ok (cont (iter1, below))

/-- [moulin_majority_full::packed::given::denominators]: loop 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.denominators_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : Slice F) (a : Std.Usize)
  (below : F) :
  Result F
  := do
  loop
    (fun (iter1, below1) => packed.given.denominators_loop0_loop0.body
      fieldScalarInst points a iter1 below1)
    (iter, below)

/-- [moulin_majority_full::packed::given::denominators]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.denominators_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let below ← fieldScalarInst.ONE
    let i := Slice.len points
    let below1 ←
      packed.given.denominators_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := i } points a below
    let t ← fieldScalarInst.inv below1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::given::denominators]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.denominators_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : Slice F)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.given.denominators_loop0.body fieldScalarInst
      points iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::given::denominators]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.denominators
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity F i
  let i1 := Slice.len points
  packed.given.denominators_loop0 fieldScalarInst
    { start := 0#usize, «end» := i1 } points out

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::new]: loop body 2:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.GivenTable.new_loop0_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (count : Std.Usize)
  (width : Std.Usize) (party_points : alloc.vec.Vec F) (g : Std.Usize)
  (points : alloc.vec.Vec F) (below : alloc.vec.Vec F) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some s =>
    let s1 := alloc.vec.Vec.deref points
    let s2 := alloc.vec.Vec.deref below
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F)
        party_points j
    let t1 ← packed.given.weight fieldScalarInst s1 s2 s t
    let i ← count * g
    let i1 ← i + j
    let i2 ← width * i1
    let i3 ← i2 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) weights
        i3
    let weights1 := index_mut_back t1
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::new]: loop 2:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.GivenTable.new_loop0_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (width : Std.Usize) (party_points : alloc.vec.Vec F)
  (weights : alloc.vec.Vec F) (g : Std.Usize) (points : alloc.vec.Vec F)
  (below : alloc.vec.Vec F) (j : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, weights1) =>
      packed.given.GivenTable.new_loop0_loop0_loop0.body fieldScalarInst count
      width party_points g points below j iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::new]: loop body 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.GivenTable.new_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (f : Std.Usize)
  (count : Std.Usize) (width : Std.Usize) (party_points : alloc.vec.Vec F)
  (g : Std.Usize) (points : alloc.vec.Vec F) (below : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let b ← packed.shape.is_zero_party count f j g
    if b
    then ok (cont (iter1, weights))
    else
      let weights1 ←
        packed.given.GivenTable.new_loop0_loop0_loop0 fieldScalarInst
          { start := 0#usize, «end» := width } count width party_points weights
          g points below j
      ok (cont (iter1, weights1))

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::new]: loop 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.GivenTable.new_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (f : Std.Usize) (count : Std.Usize)
  (width : Std.Usize) (party_points : alloc.vec.Vec F)
  (weights : alloc.vec.Vec F) (g : Std.Usize) (points : alloc.vec.Vec F)
  (below : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, weights1) => packed.given.GivenTable.new_loop0_loop0.body
      fieldScalarInst f count width party_points g points below iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::new]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.GivenTable.new_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  («at» : Slice F) (f : Std.Usize) (count : Std.Usize) (width : Std.Usize)
  (party_points : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some g =>
    let points ←
      alloc.slice.Slice.to_vec fieldScalarInst.coremarkerCopyInst.cloneInst
        «at»
    let v ← packed.shape.zero_parties parties f g
    let s := alloc.vec.Vec.deref v
    let zeros ← shamir.numbers fieldScalarInst s
    let s1 := alloc.vec.Vec.deref zeros
    let points1 ←
      alloc.vec.Vec.extend_from_slice
        fieldScalarInst.coremarkerCopyInst.cloneInst points s1
    let s2 := alloc.vec.Vec.deref points1
    let below ← packed.given.denominators fieldScalarInst s2
    let weights1 ←
      packed.given.GivenTable.new_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := count } f count width party_points weights
        g points1 below
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::new]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.GivenTable.new_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  («at» : Slice F) (f : Std.Usize) (count : Std.Usize) (width : Std.Usize)
  (party_points : alloc.vec.Vec F) (weights : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, weights1) => packed.given.GivenTable.new_loop0.body
      fieldScalarInst parties «at» f count width party_points iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::new]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.GivenTable.new
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  («at» : Slice F) (f : Std.Usize) :
  Result (packed.given.GivenTable F)
  := do
  let count := Slice.len parties
  let width := Slice.len «at»
  let party_points ← shamir.numbers fieldScalarInst parties
  let i ← count * count
  let i1 ← i * width
  let t ← fieldScalarInst.ZERO
  let weights ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i1
  let weights1 ←
    packed.given.GivenTable.new_loop0 fieldScalarInst
      { start := 0#usize, «end» := count } parties «at» f count width
      party_points weights
  ok { count, width, f, weights := weights1 }

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::to_signers]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.GivenTable.to_signers
  {F : Type} (fieldScalarInst : field.Scalar F) (shape : packed.shape.Shape) :
  Result (packed.given.GivenTable F)
  := do
  let «at» := alloc.vec.Vec.with_capacity F 1#usize
  let t ← fieldScalarInst.ZERO
  let at1 ← alloc.vec.Vec.push «at» t
  let s ← packed.shape.Shape.signers shape
  let s1 := alloc.vec.Vec.deref at1
  let i ← packed.shape.Shape.impl.f shape
  packed.given.GivenTable.new fieldScalarInst s s1 i

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::to_parties]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.GivenTable.to_parties
  {F : Type} (fieldScalarInst : field.Scalar F) (shape : packed.shape.Shape) :
  Result (packed.given.GivenTable F)
  := do
  let s ← packed.shape.Shape.impl.parties shape
  let v ← packed.shape.Shape.slot_points fieldScalarInst shape
  let s1 := alloc.vec.Vec.deref v
  let i ← packed.shape.Shape.impl.f shape
  packed.given.GivenTable.new fieldScalarInst s s1 i

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::Gives}::new]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.Gives.new
  (shape : packed.shape.Shape) : Result packed.given.Gives := do
  let reader ←
    packed.slots.SlotReader.new field.Fp.Insts.Moulin_majority_fullFieldScalar
      shape
  let s ← packed.shape.Shape.Insts.CoreCloneClone.clone shape
  let gt ←
    packed.given.GivenTable.to_parties
      field.Fp.Insts.Moulin_majority_fullFieldScalar shape
  let gt1 ←
    packed.given.GivenTable.to_signers
      field.Fp.Insts.Moulin_majority_fullFieldScalar shape
  ok { shape := s, reader, to_parties := gt, to_signers := gt1 }

/-- [moulin_majority_full::packed::given::unread]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.unread_loop.body
  (reveals : Slice packed.reveal.Reveal)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let r ← Slice.index_usize reveals i
    let i1 ← packed.reveal.Reveal.len r
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [moulin_majority_full::packed::given::unread]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.unread_loop
  (iter : core.ops.range.Range Std.Usize)
  (reveals : Slice packed.reveal.Reveal) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => packed.given.unread_loop.body reveals iter1 count1)
    (iter, count)

/-- [moulin_majority_full::packed::given::unread]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.unread
  (gives : packed.given.Gives) (reveals : Slice packed.reveal.Reveal) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i := Slice.len reveals
  let count ←
    packed.given.unread_loop { start := 0#usize, «end» := i } reveals 0#usize
  let i1 ← packed.shape.Shape.impl.k gives.shape
  let i2 ← i1 * count
  alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i2

/-- [moulin_majority_full::packed::given::fold_entry]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.fold_entry
  (gives : packed.given.Gives) (count : Std.Usize) (j : Std.Usize)
  (entry : Slice Std.U8) (read : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  let values ←
    wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar entry
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      values { «end» := count }
  packed.slots.SlotReader.fold field.Fp.Insts.Moulin_majority_fullFieldScalar
    gives.reader j s read

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::Gives}::shape]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.Gives.impl.shape
  (self : packed.given.Gives) : Result packed.shape.Shape := do
  ok self.shape

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::points]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.GivenTable.points_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (self : packed.given.GivenTable F) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec F) (place : Std.Usize) (first : Std.Usize)
  (values : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let g ← first + i2
    let b ← packed.shape.is_zero_party i i1 place g
    if b
    then ok (cont (iter1, out))
    else
      let i3 ← g % i
      let i4 ← i * i3
      let i5 ← i4 + place
      let «at» ← self.width * i5
      let i6 ← self.width * i2
      let i7 ← self.width * i2
      let i8 ← i7 + self.width
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice F) values
          { start := i6, «end» := i8 }
      let i9 ← «at» + self.width
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice F) v
          { start := «at», «end» := i9 }
      let t ← fieldScalarInst.dot s s1
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::points]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.GivenTable.points_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (self : packed.given.GivenTable F) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec F) (place : Std.Usize)
  (first : Std.Usize) (values : Slice F) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.given.GivenTable.points_loop.body
      fieldScalarInst self i i1 v place first values iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::given::{moulin_majority_full::packed::given::GivenTable<F>}::points]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.GivenTable.points
  {F : Type} (fieldScalarInst : field.Scalar F)
  (self : packed.given.GivenTable F) (place : Std.Usize) (first : Std.Usize)
  (values : Slice F) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len values
  let left_val ← i % self.width
  if left_val = 0#usize
  then
    let i1 := Slice.len values
    let i2 ← i1 / self.width
    packed.given.GivenTable.points_loop fieldScalarInst self
      { start := 0#usize, «end» := i2 } self.count self.f self.weights place
      first values out
  else
    let _ ←
      core.fmt.Arguments.from_str (Rust.toStr "each polynomial has all its values")
    fail panic

/-- [moulin_majority_full::packed::given::given_part]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.given_part
  (gives : packed.given.Gives) (sides : Array (alloc.vec.Vec field.Fp) 3#usize)
  (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← Array.index_usize sides 0#usize
  let s := alloc.vec.Vec.deref v
  let wide ←
    packed.given.GivenTable.points
      field.Fp.Insts.Moulin_majority_fullFieldScalar gives.to_parties j 0#usize
      s (alloc.vec.Vec.new field.Fp)
  let b ← packed.shape.Shape.keeps gives.shape j
  let kept ←
    if b
    then
      do
      let v1 ← Array.index_usize sides 1#usize
      let s1 := alloc.vec.Vec.deref v1
      packed.given.GivenTable.points
        field.Fp.Insts.Moulin_majority_fullFieldScalar gives.to_signers j
        0#usize s1 (alloc.vec.Vec.new field.Fp)
    else ok (alloc.vec.Vec.new field.Fp)
  let s1 := alloc.vec.Vec.deref wide
  let bytes ←
    wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s1
  let s2 := alloc.vec.Vec.deref kept
  let v1 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s2
  let s3 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s3

/-- [moulin_majority_full::packed::given::mix_if_mixed]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.mix_if_mixed
  (kind : packed.reveal.Kind) (k : Std.Usize) (x : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  let b ←
    packed.reveal.Kind.Insts.CoreCmpPartialEqKind.eq kind
      packed.reveal.Kind.Mixed
  if b
  then packed.units.mix_units k x field.Fp.ONE
  else ok x

/-- [moulin_majority_full::packed::given::given_sides]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.given_sides_loop.body
  (reveals : Slice packed.reveal.Reveal) (held : Slice (alloc.vec.Vec Std.U8))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sides : Array (alloc.vec.Vec field.Fp) 3#usize) (rooted : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    field.Fp) 3#usize) × Bool) ((Array (alloc.vec.Vec field.Fp) 3#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sides, rooted))
  | some i =>
    let v ← Slice.index_usize held i
    let s := alloc.vec.Vec.deref v
    let x ← wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
    let r ← Slice.index_usize reveals i
    let i1 ← packed.reveal.Reveal.len r
    let i2 ← k * i1
    let x1 ← alloc.vec.Vec.truncate Global x i2
    let r1 ← Slice.index_usize reveals i
    let b ←
      packed.reveal.Kind.Insts.CoreCmpPartialEqKind.eq r1.kind
        packed.reveal.Kind.Square
    if b
    then
      let v1 ← Array.index_usize sides 0#usize
      let «at» := alloc.vec.Vec.len v1
      let (v2, index_mut_back) ← Array.index_mut_usize sides 0#usize
      let i3 := alloc.vec.Vec.len x1
      let i4 ← 2#usize * i3
      let i5 ← «at» + i4
      let v3 ←
        alloc.vec.Vec.resize field.Fp.Insts.CoreCloneClone v2 i5 field.Fp.ZERO
      let sides1 := index_mut_back v3
      let (v4, index_mut_back1) ← Array.index_mut_usize sides1 0#usize
      let (s1, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          field.Fp) v4 { start := «at» }
      let i6 := alloc.vec.Vec.len x1
      let ((low, «over»), split_at_mut_back) ←
        core.slice.Slice.split_at_mut s1 i6
      let s2 := alloc.vec.Vec.deref x1
      let (r2, low1, over1) ← packed.roots.roots s2 low «over»
      let holds1 ← core.result.Result.is_ok r2
      if rooted
      then
        let s3 := split_at_mut_back (low1, over1)
        let v5 := index_mut_back2 s3
        let a := index_mut_back1 v5
        ok (cont (iter1, a, holds1))
      else
        let s3 := split_at_mut_back (low1, over1)
        let v5 := index_mut_back2 s3
        let a := index_mut_back1 v5
        ok (cont (iter1, a, false))
    else
      let r2 ← Slice.index_usize reveals i
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x1)
      let s2 ← packed.given.mix_if_mixed r2.kind k s1
      let r3 ← Slice.index_usize reveals i
      let i3 ← packed.reveal.Kind.side r3.kind
      let (v1, index_mut_back) ← Array.index_mut_usize sides i3
      let x2 := deref_mut_back s2
      let s3 := alloc.vec.Vec.deref x2
      let v2 ←
        alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v1 s3
      let a := index_mut_back v2
      ok (cont (iter1, a, rooted))

/-- [moulin_majority_full::packed::given::given_sides]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.given_sides_loop
  (iter : core.ops.range.Range Std.Usize)
  (reveals : Slice packed.reveal.Reveal) (held : Slice (alloc.vec.Vec Std.U8))
  (k : Std.Usize) (sides : Array (alloc.vec.Vec field.Fp) 3#usize)
  (rooted : Bool) :
  Result ((Array (alloc.vec.Vec field.Fp) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, sides1, rooted1) => packed.given.given_sides_loop.body reveals
      held k iter1 sides1 rooted1)
    (iter, sides, rooted)

/-- [moulin_majority_full::packed::given::given_sides]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.given_sides
  (gives : packed.given.Gives) (reveals : Slice packed.reveal.Reveal)
  (held : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Array (alloc.vec.Vec field.Fp) 3#usize) × Bool)
  := do
  let k ← packed.shape.Shape.impl.k gives.shape
  let i := Slice.len reveals
  packed.given.given_sides_loop { start := 0#usize, «end» := i } reveals held k
    (Array.make 3#usize [
      alloc.vec.Vec.new field.Fp, alloc.vec.Vec.new field.Fp, alloc.vec.Vec.new
      field.Fp
      ]) true

/-- [moulin_majority_full::packed::given::gave]: loop body 2:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.gave_loop0_loop0_loop0.body
  (told : Slice field.Fp) (read : alloc.vec.Vec field.Fp) (k : Std.Usize)
  («at» : Std.Usize) (v : Std.Usize) (cover : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some s =>
    let i ← «at» + v
    let i1 ← k * i
    let i2 ← i1 + s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) read
        i2
    let i3 ← k * cover
    let i4 ← i3 + s
    let f1 ← Slice.index_usize told i4
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let x1 ← alloc.vec.Vec.push x f2
    ok (cont (iter1, x1))

/-- [moulin_majority_full::packed::given::gave]: loop 2:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.gave_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (told : Slice field.Fp)
  (read : alloc.vec.Vec field.Fp) (k : Std.Usize) («at» : Std.Usize)
  (x : alloc.vec.Vec field.Fp) (v : Std.Usize) (cover : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, x1) => packed.given.gave_loop0_loop0_loop0.body told read k
      «at» v cover iter1 x1)
    (iter, x)

/-- [moulin_majority_full::packed::given::gave]: loop body 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.gave_loop0_loop0.body
  (reveals : Slice packed.reveal.Reveal) (told : Slice field.Fp)
  (read : alloc.vec.Vec field.Fp) (k : Std.Usize) («at» : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some v =>
    let r ← Slice.index_usize reveals i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        r.covers v
    let cover ← lift (UScalar.cast .Usize i1)
    let x1 ←
      packed.given.gave_loop0_loop0_loop0 { start := 0#usize, «end» := k } told
        read k «at» x v cover
    ok (cont (iter1, x1))

/-- [moulin_majority_full::packed::given::gave]: loop 1:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.gave_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (reveals : Slice packed.reveal.Reveal) (told : Slice field.Fp)
  (read : alloc.vec.Vec field.Fp) (k : Std.Usize) («at» : Std.Usize)
  (i : Std.Usize) (x : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, x1) => packed.given.gave_loop0_loop0.body reveals told read k
      «at» i iter1 x1)
    (iter, x)

/-- [moulin_majority_full::packed::given::gave]: loop body 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.gave_loop0.body
  (reveals : Slice packed.reveal.Reveal) (told : Slice field.Fp)
  (read : alloc.vec.Vec field.Fp) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (squared : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize × Bool) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, squared))
  | some i =>
    let r ← Slice.index_usize reveals i
    let n ← packed.reveal.Reveal.len r
    let i1 ← k * n
    let x := alloc.vec.Vec.with_capacity field.Fp i1
    let x1 ←
      packed.given.gave_loop0_loop0 { start := 0#usize, «end» := n } reveals
        told read k «at» i x
    let s := alloc.vec.Vec.deref x1
    let v ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
    let held1 ← alloc.vec.Vec.push held v
    let squared1 : Bool ←
      if squared
      then ok true
      else
        do
        let r1 ← Slice.index_usize reveals i
        packed.reveal.Kind.Insts.CoreCmpPartialEqKind.eq r1.kind
          packed.reveal.Kind.Square
    let at1 ← «at» + n
    ok (cont (iter1, held1, at1, squared1))

/-- [moulin_majority_full::packed::given::gave]: loop 0:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.gave_loop0
  (iter : core.ops.range.Range Std.Usize)
  (reveals : Slice packed.reveal.Reveal) (told : Slice field.Fp)
  (read : alloc.vec.Vec field.Fp) (k : Std.Usize)
  (held : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (squared : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, held1, at1, squared1) => packed.given.gave_loop0.body reveals
      told read k iter1 held1 at1 squared1)
    (iter, held, «at», squared)

/-- [moulin_majority_full::packed::given::gave]: loop body 3:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.gave_loop1.body
  (s : packed.shape.Shape) (sr : packed.slots.SlotReader field.Fp)
  (gt : packed.given.GivenTable field.Fp)
  (gt1 : packed.given.GivenTable field.Fp)
  (sides : Array (alloc.vec.Vec field.Fp) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some j =>
    let v ←
      packed.given.given_part
        { shape := s, reader := sr, to_parties := gt, to_signers := gt1 } sides
        j
    let private1 ← alloc.vec.Vec.push «private» v
    ok (cont (iter1, private1))

/-- [moulin_majority_full::packed::given::gave]: loop 3:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.gave_loop1
  (iter : core.ops.range.Range Std.Usize) (s : packed.shape.Shape)
  (sr : packed.slots.SlotReader field.Fp)
  (gt : packed.given.GivenTable field.Fp)
  (gt1 : packed.given.GivenTable field.Fp)
  (sides : Array (alloc.vec.Vec field.Fp) 3#usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => packed.given.gave_loop1.body s sr gt gt1 sides
      iter1 private1)
    (iter, «private»)

/-- [moulin_majority_full::packed::given::gave]: loop body 4:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.given.gave_loop2.body
  (s : packed.shape.Shape) (sr : packed.slots.SlotReader field.Fp)
  (gt : packed.given.GivenTable field.Fp)
  (gt1 : packed.given.GivenTable field.Fp)
  (sides : Array (alloc.vec.Vec field.Fp) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some j =>
    let v ←
      packed.given.given_part
        { shape := s, reader := sr, to_parties := gt, to_signers := gt1 } sides
        j
    let private1 ← alloc.vec.Vec.push «private» v
    ok (cont (iter1, private1))

/-- [moulin_majority_full::packed::given::gave]: loop 4:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.given.gave_loop2
  (iter : core.ops.range.Range Std.Usize) (s : packed.shape.Shape)
  (sr : packed.slots.SlotReader field.Fp)
  (gt : packed.given.GivenTable field.Fp)
  (gt1 : packed.given.GivenTable field.Fp)
  (sides : Array (alloc.vec.Vec field.Fp) 3#usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => packed.given.gave_loop2.body s sr gt gt1 sides
      iter1 private1)
    (iter, «private»)

/-- [moulin_majority_full::packed::given::gave]:
    Source: 'moulin/majority-full/src/packed/given.rs' -/
def _root_.moulin_majority_full.packed.given.gave
  (gives : packed.given.Gives) (reveals : Slice packed.reveal.Reveal)
  (told : Slice field.Fp) (read : alloc.vec.Vec field.Fp) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) End)
  := do
  let k ← packed.shape.Shape.impl.k gives.shape
  let m ← packed.shape.Shape.m gives.shape
  let i := Slice.len reveals
  let held := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len reveals
  let (held1, squared) ←
    packed.given.gave_loop0 { start := 0#usize, «end» := i1 } reveals told read
      k held 0#usize false
  core.mem.drop read
  let s := alloc.vec.Vec.deref held1
  let (sides, rooted) ← packed.given.given_sides gives reveals s
  if squared
  then
    let r ← check Test.SquareOrBit rooted
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let «private» := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) m
      let private1 ←
        packed.given.gave_loop1 { start := 0#usize, «end» := m } gives.shape
          gives.reader gives.to_parties gives.to_signers sides «private»
      let v ← Array.index_usize sides 2#usize
      let s1 := alloc.vec.Vec.deref v
      let v1 ←
        wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s1
      ok (core.result.Result.Ok (v1, private1, held1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
        (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (core.convert.FromSame End)
        residual
  else
    let «private» := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) m
    let private1 ←
      packed.given.gave_loop2 { start := 0#usize, «end» := m } gives.shape
        gives.reader gives.to_parties gives.to_signers sides «private»
    let v ← Array.index_usize sides 2#usize
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s1
    ok (core.result.Result.Ok (v1, private1, held1))

end moulin_majority_full
