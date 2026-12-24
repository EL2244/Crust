-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.Profile
import Rust.FrazilLarge.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::view::weights]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.weights_loop0.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (t : large_engine.points.Terms)
  (panel : Slice Std.Usize) (j : Std.Usize) (x : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some i =>
    let i1 ← Slice.index_usize panel i
    if i1 != j
    then
      let i2 ← Slice.index_usize panel i
      let a ← large_engine.points.Terms.point large_enginebaseBaseInst t i2
      let a1 ← large_engine.points.sub large_enginebaseBaseInst x a
      let below1 ← large_engine.points.mul large_enginebaseBaseInst below a1
      ok (cont (iter1, below1))
    else ok (cont (iter1, below))

/-- [frazil_large::view::weights]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.weights_loop0
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (t : large_engine.points.Terms)
  (panel : Slice Std.Usize) (j : Std.Usize) (x : Array Std.U64 8#usize)
  (below : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, below1) => view.weights_loop0.body large_enginebaseBaseInst t
      panel j x iter1 below1)
    (iter, below)

/-- [frazil_large::view::weights]: loop body 2:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.weights_loop1_loop0.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (t : large_engine.points.Terms)
  (panel : Slice Std.Usize) (j : Std.Usize) («at» : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (above : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done above)
  | some i =>
    let i1 ← Slice.index_usize panel i
    if i1 != j
    then
      let i2 ← Slice.index_usize panel i
      let a ← large_engine.points.Terms.point large_enginebaseBaseInst t i2
      let a1 ← large_engine.points.sub large_enginebaseBaseInst «at» a
      let above1 ← large_engine.points.mul large_enginebaseBaseInst above a1
      ok (cont (iter1, above1))
    else ok (cont (iter1, above))

/-- [frazil_large::view::weights]: loop 2:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.weights_loop1_loop0
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (t : large_engine.points.Terms)
  (panel : Slice Std.Usize) (j : Std.Usize) (above : Array Std.U64 8#usize)
  («at» : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, above1) => view.weights_loop1_loop0.body
      large_enginebaseBaseInst t panel j «at» iter1 above1)
    (iter, above)

/-- [frazil_large::view::weights]: loop body 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.weights_loop1.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (t : large_engine.points.Terms)
  (panel : Slice Std.Usize) (j : Std.Usize) (below : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let «at» ← large_engine.points.Terms.slot large_enginebaseBaseInst t s
    let i := Slice.len panel
    let above ←
      view.weights_loop1_loop0 large_enginebaseBaseInst
        { start := 0#usize, «end» := i } t panel j below «at»
    let out1 ← alloc.vec.Vec.push out above
    ok (cont (iter1, out1))

/-- [frazil_large::view::weights]: loop 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.weights_loop1
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (t : large_engine.points.Terms)
  (panel : Slice Std.Usize) (j : Std.Usize) (below : Array Std.U64 8#usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => view.weights_loop1.body large_enginebaseBaseInst t
      panel j below iter1 out1)
    (iter, out)

/-- [frazil_large::view::weights]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.weights
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (p : profile.Profile)
  (panel : Slice Std.Usize) (j : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let x ← large_engine.points.Terms.point large_enginebaseBaseInst p.terms j
  let below ← large_engine.points.constant 1#u64
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) count
  let i := Slice.len panel
  let below1 ←
    view.weights_loop0 large_enginebaseBaseInst
      { start := 0#usize, «end» := i } p.terms panel j x below
  let below2 ← large_engine.points.inverse large_enginebaseBaseInst below1
  view.weights_loop1 large_enginebaseBaseInst
    { start := 0#usize, «end» := count } p.terms panel j below2 out

/-- [frazil_large::view::phases]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.phases_loop.body
  (w : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← lift (UScalar.cast .U64 i1)
    let f ← moulin_core.field.Fq.reduce i2
    let i3 ← moulin_core.lift.phase f
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [frazil_large::view::phases]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.phases_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U32)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => view.phases_loop.body w iter1 out1)
    (iter, out)

/-- [frazil_large::view::phases]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.phases (w : Slice Std.U32) : Result (alloc.vec.Vec Std.U16) := do
  let i := Slice.len w
  let out := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 := Slice.len w
  view.phases_loop { start := 0#usize, «end» := i1 } w out

/-- [frazil_large::view::times]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.times
  (group : key.Group) (v : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a := Array.repeat 256#usize 0#u32
  let x := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 v
  let s3 := as_flattened_mut_back s2
  let x1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice x1)
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut out)
  let s6 ← mldsa.ring.Matrix.times group.a s4 s5
  let out1 := to_slice_mut_back1 s6
  let s7 ← lift (Array.to_slice out1)
  let s8 ← core.slice.SliceArray.as_flattened s7
  alloc.slice.Slice.to_vec core.clone.CloneU32 s8

/-- [frazil_large::view::{frazil_large::view::Name}::bytes]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.Name.bytes
  (self : view.Name) (first : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.batch
      { «end» := first }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .U16 self.index)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [frazil_large::view::nodes]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.nodes_loop.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (p : profile.Profile)
  (holders : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize holders i
    let a ← large_engine.points.Terms.point large_enginebaseBaseInst p.terms i1
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [frazil_large::view::nodes]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.nodes_loop
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (holders : Slice Std.Usize) (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => view.nodes_loop.body large_enginebaseBaseInst p
      holders iter1 out1)
    (iter, out)

/-- [frazil_large::view::nodes]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.nodes
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (p : profile.Profile)
  (holders : Slice Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let i := Slice.len holders
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) i
  let i1 := Slice.len holders
  view.nodes_loop large_enginebaseBaseInst { start := 0#usize, «end» := i1 } p
    holders out

/-- [frazil_large::view::combine]: loop body 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.combine_loop0_loop0.body
  (term : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize out c
    let i1 ← Array.index_usize term c
    let i2 ← large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add i i1
    let a ← Array.update out c i2
    ok (cont (iter1, a))

/-- [frazil_large::view::combine]: loop 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.combine_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize)
  (term : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => view.combine_loop0_loop0.body term iter1 out1)
    (iter, out)

/-- [frazil_large::view::combine]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.combine_loop0.body
  (weights : Slice (Array Std.U64 8#usize)) (x : Slice (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize x i
    let a1 ← Slice.index_usize weights i
    let term ←
      large_engine.points.mul
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 a a1
    let out1 ←
      view.combine_loop0_loop0 { start := 0#usize, «end» := 8#usize } out term
    ok (cont (iter1, out1))

/-- [frazil_large::view::combine]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.combine_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.U64 8#usize)) (x : Slice (Array Std.U64 8#usize))
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => view.combine_loop0.body weights x iter1 out1)
    (iter, out)

/-- [frazil_large::view::combine]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.combine
  (weights : Slice (Array Std.U64 8#usize)) (x : Slice (Array Std.U64 8#usize))
  :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let i := Slice.len x
  view.combine_loop0 { start := 0#usize, «end» := i } weights x out

/-- [frazil_large::view::trace]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.trace_loop.body
  (x : Array Std.U64 8#usize) (traces : Array Std.U64 15#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize traces c
    let i1 ← Array.index_usize x c
    let i2 ← large_engine.base.Wide.Insts.Large_engineBaseBaseU64.mul i i1
    let out1 ← large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add out i2
    ok (cont (iter1, out1))

/-- [frazil_large::view::trace]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.trace_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 8#usize)
  (traces : Array Std.U64 15#usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => view.trace_loop.body x traces iter1 out1)
    (iter, out)

/-- [frazil_large::view::trace]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.trace (x : Array Std.U64 8#usize) : Result Std.U64 := do
  let traces ←
    large_engine.points.traces
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64
  view.trace_loop { start := 0#usize, «end» := 8#usize } x traces 0#u64

/-- [frazil_large::view::put_point]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.put_point_loop.body
  (x : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← 8#usize * c
    let i1 ← 8#usize * c
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize x c
    let a ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [frazil_large::view::put_point]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.put_point_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 8#usize)
  (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, out1) => view.put_point_loop.body x iter1 out1)
    (iter, out)

/-- [frazil_large::view::put_point]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.put_point
  (x : Array Std.U64 8#usize) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  view.put_point_loop { start := 0#usize, «end» := 8#usize } x out

/-- [frazil_large::view::readers]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.readers_loop0.body
  (traces : Array Std.U64 15#usize) (iter : core.ops.range.Range Std.Usize)
  (gram : large_engine.base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    large_engine.base.Matrix) large_engine.base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gram)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← i % 8#usize
    let i3 ← i1 + i2
    let i4 ← Array.index_usize traces i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        gram.at i
    let v := index_mut_back i4
    ok (cont (iter1, { gram with «at» := v }))

/-- [frazil_large::view::readers]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.readers_loop0
  (iter : core.ops.range.Range Std.Usize) (traces : Array Std.U64 15#usize)
  (gram : large_engine.base.Matrix) :
  Result large_engine.base.Matrix
  := do
  loop
    (fun (iter1, gram1) => view.readers_loop0.body traces iter1 gram1)
    (iter, gram)

/-- [frazil_large::view::readers]: loop body 2:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.readers_loop1_loop0.body
  (back : large_engine.base.Matrix) (b : Std.Usize)
  (row : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U64 8#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 5#usize)) ((Array (Array Std.U64 8#usize) 5#usize) ×
    large_engine.base.Matrix))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, back))
  | some i =>
    let i1 ← i / 8#usize
    let a ← Array.index_usize out b
    let i2 ← Array.index_usize a i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        back.at i
    let i4 ← i % 8#usize
    let i5 ← Array.index_usize row i4
    let i6 ← large_engine.base.Wide.Insts.Large_engineBaseBaseU64.mul i3 i5
    let i7 ← large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add i2 i6
    let i8 ← i / 8#usize
    let (a1, index_mut_back) ← Array.index_mut_usize out b
    let a2 ← Array.update a1 i8 i7
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [frazil_large::view::readers]: loop 2:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.readers_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U64 8#usize) 5#usize)
  (back : large_engine.base.Matrix) (b : Std.Usize)
  (row : Array Std.U64 8#usize) :
  Result ((Array (Array Std.U64 8#usize) 5#usize) × large_engine.base.Matrix)
  := do
  loop
    (fun (iter1, out1) => view.readers_loop1_loop0.body back b row iter1 out1)
    (iter, out)

/-- [frazil_large::view::readers]: loop body 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.readers_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U64 8#usize) 5#usize)
  (back : large_engine.base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 5#usize) × large_engine.base.Matrix) (Array (Array Std.U64
    8#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let row ←
      if b < 4#usize
      then Array.index_usize large_engine.points.OUT b
      else large_engine.points.constant 1#u64
    let (out1, back1) ←
      view.readers_loop1_loop0 { start := 0#usize, «end» := 64#usize } out back
        b row
    ok (cont (iter1, out1, back1))

/-- [frazil_large::view::readers]: loop 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.readers_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U64 8#usize) 5#usize)
  (back : large_engine.base.Matrix) :
  Result (Array (Array Std.U64 8#usize) 5#usize)
  := do
  loop
    (fun (iter1, out1, back1) => view.readers_loop1.body iter1 out1 back1)
    (iter, out, back)

/-- [frazil_large::view::readers]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.readers : Result (Array (Array Std.U64 8#usize) 5#usize) := do
  let traces ←
    large_engine.points.traces
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64
  let gram ← large_engine.base.Matrix.new 8#usize 8#usize
  let a := Array.repeat 8#usize 0#u64
  let out := Array.repeat 5#usize a
  let gram1 ←
    view.readers_loop0 { start := 0#usize, «end» := 64#usize } traces gram
  let o ←
    large_engine.base.Matrix.inverse
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 gram1
  let back ← core.option.Option.expect o (Rust.toStr "the trace form is perfect")
  view.readers_loop1 { start := 0#usize, «end» := 5#usize } out back

/-- [frazil_large::view::offsets]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.offsets
  (group : key.Group) : Result moulin_core.pick.OffsetTable := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      group.pk { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let rho1 := to_slice_mut_back s2
  let m ← moulin_core.fips.Matrix.expand rho1
  moulin_core.pick.OffsetTable.new m

/-- [frazil_large::view::POINT]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.POINT : Std.Usize := 64#usize

/-- [frazil_large::view::take_point]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.take_point_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) (word : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U8 8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i ← 8#usize * c
    let i1 ← 8#usize * c
    let i2 ← i1 + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i3 ← lift (core.num.U64.from_le_bytes word1)
    let a ← Array.update out c i3
    ok (cont (iter1, a, word1))

/-- [frazil_large::view::take_point]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.take_point_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize)
  (word : Array Std.U8 8#usize) (b : Slice Std.U8) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1, word1) => view.take_point_loop.body b iter1 out1 word1)
    (iter, out, word)

/-- [frazil_large::view::take_point]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.take_point (b : Slice Std.U8) : Result (Array Std.U64 8#usize) := do
  let out := Array.repeat 8#usize 0#u64
  let word := Array.repeat 8#usize 0#u8
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := view.POINT }
  view.take_point_loop { start := 0#usize, «end» := 8#usize } out word b1

/-- [frazil_large::view::list]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.list_loop.body
  (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (a, _) ← Slice.index_usize positions i
    let s ← lift (Array.to_slice a)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    let (_, n) ← Slice.index_usize positions i
    let v ← view.Name.bytes n 64#usize
    let s1 := alloc.vec.Vec.deref v
    let all2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all1 s1
    ok (cont (iter1, all2))

/-- [frazil_large::view::list]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.list_loop
  (iter : core.ops.range.Range Std.Usize)
  (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => view.list_loop.body positions iter1 all1)
    (iter, all)

/-- [frazil_large::view::list]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.list
  (group : key.Group) (set : Slice Std.U8) (mu : Array Std.U8 64#usize)
  (coin : view.Name) (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  :
  Result (Array Std.U8 64#usize)
  := do
  let all ← view.Name.bytes coin 64#usize
  let i := Slice.len positions
  let i1 ← lift (UScalar.cast .U8 i)
  let all1 ← alloc.vec.Vec.push all i1
  let i2 := Slice.len positions
  let all2 ← view.list_loop { start := 0#usize, «end» := i2 } positions all1
  let s ← lift (Array.to_slice group.kid)
  let s1 ← lift (Array.to_slice mu)
  let s2 := alloc.vec.Vec.deref all2
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, set, s1, s2 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/list") s3

/-- [frazil_large::view::LIST]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.LIST : Std.U8 := 0#u8

/-- [frazil_large::view::RELEASE]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.RELEASE : Std.U8 := 2#u8

/-- [frazil_large::view::shift]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.shift_loop.body
  (s : mldsa.keccak.Stream) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.U32))
    (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len out
  let i1 ← Array.index_usize profile.PLACES 0#usize
  if i < i1
  then
    let (b, s1) ← mldsa.keccak.Stream.byte s
    let i2 ← lift (b &&& 15#u8)
    let out1 ←
      if i2 < 9#u8
      then
        do
        let i3 ← lift (UScalar.cast .U32 b)
        let i4 ← lift (i3 &&& 15#u32)
        let i5 ← mldsa.ring.sub 4#u32 i4
        alloc.vec.Vec.push out i5
      else ok out
    let i3 ← b >>> 4#i32
    if i3 < 9#u8
    then
      let i4 ← lift (UScalar.cast .U32 b)
      let i5 ← i4 >>> 4#i32
      let i6 ← mldsa.ring.sub 4#u32 i5
      let out2 ← alloc.vec.Vec.push out1 i6
      ok (cont (s1, out2))
    else ok (cont (s1, out1))
  else ok (done out)

/-- [frazil_large::view::shift]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.shift_loop
  (s : mldsa.keccak.Stream) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (s1, out1) => view.shift_loop.body s1 out1)
    (s, out)

/-- [frazil_large::view::shift]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.shift
  (coin : Slice Std.U8) (first : Array Std.U8 64#usize) (position : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice first)
  let i ← lift (UScalar.cast .U8 position)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ coin, s, s1 ]))
  let s3 ← seed_engine.hash.oracle (Rust.toStr "frazil-large/shift") s2
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U32 i2
  let out1 ← view.shift_loop s3 out
  let i3 ← Array.index_usize profile.PLACES 0#usize
  alloc.vec.Vec.truncate Global out1 i3

/-- [frazil_large::view::MARGIN]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.MARGIN : Std.I32 := 122#i32

/-- [frazil_large::view::picked]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.picked_loop0.body
  (w : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (moved : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done moved)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) moved
        i
    let i2 ← Slice.index_usize w i
    let i3 ← i1 + i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        moved i
    let i4 ← lift (i3 &&& 16383#u16)
    let moved1 := index_mut_back i4
    ok (cont (iter1, moved1))

/-- [frazil_large::view::picked]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.picked_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U16)
  (moved : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, moved1) => view.picked_loop0.body w iter1 moved1)
    (iter, moved)

/-- [frazil_large::view::picked]: loop body 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.picked_loop1.body
  (offset : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (shift : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shift)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) shift
        i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        offset i
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← mldsa.ring.from_signed i3
    let i5 ← mldsa.ring.add i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        shift i
    let shift1 := index_mut_back i5
    ok (cont (iter1, shift1))

/-- [frazil_large::view::picked]: loop 1:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.picked_loop1
  (iter : core.ops.range.Range Std.Usize) (shift : alloc.vec.Vec Std.U32)
  (offset : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, shift1) => view.picked_loop1.body offset iter1 shift1)
    (iter, shift)

/-- [frazil_large::view::picked]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.picked
  (p : (key.Group × moulin_core.pick.OffsetTable))
  (t : ((Array Std.U8 64#usize) × (Slice Std.U8) × (Array Std.U8 64#usize)))
  (position : Std.Usize) (w : Slice Std.U16) :
  Result (Option view.Picked)
  := do
  let (group, table) := p
  let (mu, coin, first) := t
  let shift ← view.shift coin first position
  let s := alloc.vec.Vec.deref shift
  let v ← view.times group s
  let s1 := alloc.vec.Vec.deref v
  let moved ← view.phases s1
  let i := alloc.vec.Vec.len moved
  let moved1 ← view.picked_loop0 { start := 0#usize, «end» := i } w moved
  let s2 := alloc.vec.Vec.deref moved1
  let o ← moulin_core.pick.pick table view.MARGIN mu s2
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let offset ← moulin_core.pick.Pick.impl.offset val
    let i1 := alloc.vec.Vec.len shift
    let shift1 ←
      view.picked_loop1 { start := 0#usize, «end» := i1 } shift offset
    ok (some { shift := shift1, pick := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      view.Picked residual

/-- [frazil_large::view::add]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.add_loop.body
  (pad : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Slice.index_usize pad i
    let i2 ← Slice.index_usize bytes i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update bytes i i3
    ok (cont (iter1, s))

/-- [frazil_large::view::add]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.add_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (pad : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => view.add_loop.body pad iter1 bytes1)
    (iter, bytes)

/-- [frazil_large::view::add]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.add
  (bytes : Slice Std.U8) (pad : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len bytes
  view.add_loop { start := 0#usize, «end» := i } bytes pad

/-- [frazil_large::view::cover]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.cover
  (label : Str) (parts : Slice (Slice Std.U8)) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len bytes
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← seed_engine.hash.oracle label parts
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let v2 := deref_mut_back1 s2
  let pad1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad1
  let s3 := alloc.vec.Vec.deref v3
  view.add bytes s3

/-- [frazil_large::view::wrap]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.wrap
  (d : Array Std.U8 64#usize) (j : Std.Usize) (key1 : Slice Std.U8)
  (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, key1 ]))
  view.cover (Rust.toStr "frazil-large/wrap") s2 bytes

/-- [frazil_large::view::chain]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.chain
  (second : Array Std.U8 64#usize) (j : Std.Usize) (key1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice second)
  let i ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, key1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/chain") s2

/-- [frazil_large::view::number]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.number_loop.body
  (picks : Slice view.Picked) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let p ← Slice.index_usize picks i
    let s ← lift (Array.to_slice p.pick.ctilde)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    let p1 ← Slice.index_usize picks i
    let i1 ← lift (UScalar.cast .U32 p1.pick.offset)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let all2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all1 s1
    ok (cont (iter1, all2))

/-- [frazil_large::view::number]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.number_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice view.Picked)
  (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => view.number_loop.body picks iter1 all1)
    (iter, all)

/-- [frazil_large::view::number]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.number
  (first : Array Std.U8 64#usize) (coin : Slice Std.U8)
  (picks : Slice view.Picked) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len picks
  let i1 ← 52#usize * i
  let all := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len picks
  let all1 ← view.number_loop { start := 0#usize, «end» := i2 } picks all
  let s ← lift (Array.to_slice first)
  let s1 := alloc.vec.Vec.deref all1
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, coin, s1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/number") s2

/-- [frazil_large::view::NUMBER]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.NUMBER : Std.U8 := 1#u8

/-- [frazil_large::view::given]: loop body 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil_large.view.given_loop.body
  (keeper : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if i != keeper
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_large::view::given]: loop 0:
    Source: 'frazil-large/src/view.rs' -/
@[rust_loop]
def _root_.frazil_large.view.given_loop
  (iter : core.ops.range.Range Std.Usize) (keeper : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => view.given_loop.body keeper iter1 out1)
    (iter, out)

/-- [frazil_large::view::given]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.given
  (p : profile.Profile) (keeper : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize p.terms.f
  let i ← p.terms.f + 1#usize
  view.given_loop { start := 0#usize, «end» := i } keeper out

/-- [frazil_large::view::body_bytes]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.body_bytes (p : profile.Profile) : Result Std.Usize := do
  let i ← 32#usize * p.t
  let i1 ← lift (UScalar.cast_fromBool .Usize p.chain)
  let i2 ← 1#usize + i1
  let i3 ← i * i2
  let i4 ← profile.Profile.bundles p
  let i5 ← 23#usize * i4
  let i6 ← i5 / 8#usize
  i3 + i6

/-- [frazil_large::view::release]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.release
  (d : Array Std.U8 64#usize) (count : Std.Usize) (numbers : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 count)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, numbers ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/release") s2

/-- [frazil_large::view::lock]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.lock
  (d : Array Std.U8 64#usize) (position : Std.Usize) (j : Std.Usize)
  (key1 : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let i1 ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, key1 ]))
  view.cover (Rust.toStr "frazil-large/lock") s2 bytes

/-- [frazil_large::view::hide]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.hide
  (d : Array Std.U8 64#usize) (position : Std.Usize) (j : Std.Usize)
  (chain : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let i1 ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s2 ← lift (Array.to_slice chain)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  view.cover (Rust.toStr "frazil-large/body") s3 bytes

/-- [frazil_large::view::next]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.next
  (chain : Array Std.U8 64#usize) (key1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice chain)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, key1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/next") s1

/-- [frazil_large::view::NEXT]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.NEXT : Std.U8 := 3#u8

/-- [frazil_large::view::COMMITMENT]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.COMMITMENT : Std.Usize := 2688#usize

/-- [frazil_large::view::CLOSE]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.CLOSE : Std.U8 := 4#u8

/-- [frazil_large::view::SPEND]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.SPEND : Std.U8 := 5#u8

/-- [frazil_large::view::DROP]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.DROP : Std.U8 := 6#u8

/-- [frazil_large::view::SHOW]
    Source: 'frazil-large/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.view.SHOW : Std.U8 := 7#u8

/-- [frazil_large::view::{impl core::clone::Clone for frazil_large::view::Name}::clone]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.Name.Insts.CoreCloneClone.clone
  (self : view.Name) : Result view.Name := do
  ok self

/-- Trait implementation: [frazil_large::view::{impl core::clone::Clone for frazil_large::view::Name}]
    Source: 'frazil-large/src/view.rs' -/
@[reducible]
def _root_.frazil_large.view.Name.Insts.CoreCloneClone : core.clone.Clone view.Name := {
  clone := view.Name.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_large::view::{impl core::marker::Copy for frazil_large::view::Name}]
    Source: 'frazil-large/src/view.rs' -/
@[reducible]
def _root_.frazil_large.view.Name.Insts.CoreMarkerCopy : core.marker.Copy view.Name := {
  cloneInst := view.Name.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_large::view::{impl core::marker::StructuralPartialEq for frazil_large::view::Name}]
    Source: 'frazil-large/src/view.rs' -/
@[reducible]
def _root_.frazil_large.view.Name.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq view.Name := {
}

/-- [frazil_large::view::{impl core::cmp::PartialEq<frazil_large::view::Name> for frazil_large::view::Name}::eq]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.Name.Insts.CoreCmpPartialEqName.eq
  (self : view.Name) (other : view.Name) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.batch
      other.batch
  if b
  then ok (self.index = other.index)
  else ok false

/-- Trait implementation: [frazil_large::view::{impl core::cmp::PartialEq<frazil_large::view::Name> for frazil_large::view::Name}]
    Source: 'frazil-large/src/view.rs' -/
@[reducible]
impl_def view.Name.Insts.CoreCmpPartialEqName : core.cmp.PartialEq view.Name
  view.Name := {
  eq := view.Name.Insts.CoreCmpPartialEqName.eq
  ne := core.cmp.PartialEq.ne.trait_default
    view.Name.Insts.CoreCmpPartialEqName
}

/-- [frazil_large::view::{impl core::cmp::Eq for frazil_large::view::Name}::assert_fields_are_eq]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.Name.Insts.CoreCmpEq.assert_fields_are_eq
  (self : view.Name) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_large::view::{impl core::cmp::Eq for frazil_large::view::Name}]
    Source: 'frazil-large/src/view.rs' -/
@[reducible]
def _root_.frazil_large.view.Name.Insts.CoreCmpEq : core.cmp.Eq view.Name := {
  partialEqInst := view.Name.Insts.CoreCmpPartialEqName
  assert_fields_are_eq := view.Name.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_large::view::attempt]:
    Source: 'frazil-large/src/view.rs' -/
def _root_.frazil_large.view.attempt
  («name» : view.Name) (commitment : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let v ← view.Name.bytes «name» 64#usize
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, commitment ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/attempt") s1

end frazil_large
