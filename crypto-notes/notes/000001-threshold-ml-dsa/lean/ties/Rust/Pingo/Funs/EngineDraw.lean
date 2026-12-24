-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.EngineExt
import Rust.Pingo.Funs.EngineSmall
import Rust.Pingo.Funs.Hash
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Seeds
import Rust.Pingo.Funs.Stream
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.new_loop0.body
  (me : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (ratio : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ratio)
  | some u =>
    let i ← lift (UScalar.cast .U8 u)
    let i1 ← i + 1#u8
    let i2 ← lift (me ^^^ i1)
    let i3 ← lift (UScalar.cast .U8 u)
    let i4 ← i3 + 1#u8
    let i5 ← engine.small.inverse i4
    let i6 ← engine.small.mul i2 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        ratio u
    let ratio1 := index_mut_back i6
    ok (cont (iter1, ratio1))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.new_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.U8)
  (ratio : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, ratio1) => engine.draw.Order.new_loop0.body me iter1 ratio1)
    (iter, ratio)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop body 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.new_loop1_loop0.body
  (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (phi : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phi)
  | some u =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← i1 >>> u
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          ratio u
      let phi1 ← engine.small.mul phi i4
      ok (cont (iter1, phi1))
    else ok (cont (iter1, phi))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (ratio : alloc.vec.Vec Std.U8) (i : Std.Usize) (phi : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, phi1) => engine.draw.Order.new_loop1_loop0.body v ratio i
      iter1 phi1)
    (iter, phi)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop body 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.new_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done by_weight)
  | some i1 =>
    let phi ←
      engine.draw.Order.new_loop1_loop0 { start := 0#usize, «end» := i } v
        ratio i1 1#u8
    let i2 ← lift (UScalar.cast .Usize phi)
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) by_weight i2
    let v2 ← alloc.vec.Vec.push v1 i1
    let by_weight1 := index_mut_back v2
    ok (cont (iter1, by_weight1))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.new_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec Std.U8)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, by_weight1) => engine.draw.Order.new_loop1.body i v ratio
      iter1 by_weight1)
    (iter, by_weight)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop body 4:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.new_loop2_loop0.body
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (steps : Std.Usize)
  (phi : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec (Array Std.Usize 4#usize))
  (weights : alloc.vec.Vec (Array Std.U8 4#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 4#usize)) × (alloc.vec.Vec (Array Std.U8 4#usize)) × Std.Usize)
    ((alloc.vec.Vec (Array Std.Usize 4#usize)) × (alloc.vec.Vec (Array Std.U8
    4#usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sets, weights, «at»))
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) by_weight phi
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let i1 ← «at» % steps
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) sets i1
    let i2 ← «at» / steps
    let a1 ← Array.update a i2 i
    let i3 ← «at» % steps
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 4#usize)) weights i3
    let i4 ← «at» / steps
    let i5 ← lift (UScalar.cast .U8 phi)
    let a3 ← Array.update a2 i4 i5
    let at1 ← «at» + 1#usize
    let v1 := index_mut_back1 a3
    let v2 := index_mut_back a1
    ok (cont (iter1, v2, v1, at1))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop 4:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.new_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (steps : Std.Usize)
  (sets : alloc.vec.Vec (Array Std.Usize 4#usize))
  (weights : alloc.vec.Vec (Array Std.U8 4#usize)) («at» : Std.Usize)
  (phi : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 4#usize)) × (alloc.vec.Vec (Array
    Std.U8 4#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, sets1, weights1, at1) =>
      engine.draw.Order.new_loop2_loop0.body by_weight steps phi iter1 sets1
      weights1 at1)
    (iter, sets, weights, «at»)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop body 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.new_loop2.body
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (steps : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec (Array Std.Usize 4#usize))
  (weights : alloc.vec.Vec (Array Std.U8 4#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 4#usize)) × (alloc.vec.Vec (Array Std.U8 4#usize)) × Std.Usize)
    ((alloc.vec.Vec (Array Std.Usize 4#usize)) × (alloc.vec.Vec (Array Std.U8
    4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sets, weights))
  | some phi =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) by_weight phi
    let i := alloc.vec.Vec.len v
    let (sets1, weights1, at1) ←
      engine.draw.Order.new_loop2_loop0 { start := 0#usize, «end» := i }
        by_weight steps sets weights «at» phi
    ok (cont (iter1, sets1, weights1, at1))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]: loop 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.new_loop2
  (iter : core.ops.range.Range Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (steps : Std.Usize)
  (sets : alloc.vec.Vec (Array Std.Usize 4#usize))
  (weights : alloc.vec.Vec (Array Std.U8 4#usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 4#usize)) × (alloc.vec.Vec (Array
    Std.U8 4#usize)))
  := do
  loop
    (fun (iter1, sets1, weights1, at1) => engine.draw.Order.new_loop2.body
      by_weight steps iter1 sets1 weights1 at1)
    (iter, sets, weights, «at»)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::new]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.Order.new (p : engine.Parts) : Result engine.draw.Order := do
  let i ← lift (UScalar.cast .U8 p.place)
  let me ← i + 1#u8
  let ratio ← alloc.vec.from_elem core.clone.CloneU8 0#u8 p.seeds.t
  let ratio1 ←
    engine.draw.Order.new_loop0 { start := 0#usize, «end» := p.seeds.t } me
      ratio
  let by_weight ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
      (alloc.vec.Vec.new Std.Usize) 256#usize
  let i1 := alloc.vec.Vec.len p.seeds.sets
  let by_weight1 ←
    engine.draw.Order.new_loop1 { start := 0#usize, «end» := i1 } p.seeds.t
      p.seeds.sets ratio1 by_weight
  let i2 := alloc.vec.Vec.len p.seeds.sets
  let steps ← core.num.Usize.div_ceil i2 stream.LANES
  let a := Array.repeat 4#usize 0#usize
  let sets ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneUsize) a
      steps
  let a1 := Array.repeat 4#usize 0#u8
  let weights ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU8) a1
      steps
  let (sets1, weights1) ←
    engine.draw.Order.new_loop2 { start := 0#usize, «end» := 256#usize }
      by_weight1 steps sets weights 0#usize
  ok { sets := sets1, weights := weights1 }

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::start]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.Order.start
  (self : engine.draw.Order) (p : engine.Parts) (step : Std.Usize)
  (on : stream.Start) (four : stream.Four) :
  Result stream.Four
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.Usize
      4#usize)) self.sets step
  let i1 ← Array.index_usize i 0#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) p.seeds.seeds i1
  let i2 ← Array.index_usize i 1#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) p.seeds.seeds i2
  let i3 ← Array.index_usize i 2#usize
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) p.seeds.seeds i3
  let i4 ← Array.index_usize i 3#usize
  let a3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) p.seeds.seeds i4
  let i5 ← Array.index_usize i 0#usize
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      p.seeds.groups i5
  let i7 ← Array.index_usize i 1#usize
  let i8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      p.seeds.groups i7
  let i9 ← Array.index_usize i 2#usize
  let i10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      p.seeds.groups i9
  let i11 ← Array.index_usize i 3#usize
  let i12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      p.seeds.groups i11
  stream.Four.start four on (Array.make 4#usize [ a, a1, a2, a3 ])
    (Array.make 4#usize [ i6, i8, i10, i12 ])

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop body 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.flush_loop0_loop0_loop0.body
  (sums : Slice (Array Std.U64 4#usize)) (n : Std.Usize) (lane : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some w =>
    let a ← Slice.index_usize sums w
    let i ← Array.index_usize a lane
    let i1 ← c * n
    let i2 ← i1 + w
    let i3 ← Slice.index_usize planes i2
    let i4 ← lift (i3 ^^^ i)
    let s ← Slice.update planes i2 i4
    ok (cont (iter1, s))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.flush_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (planes : Slice Std.U64)
  (n : Std.Usize) (lane : Std.Usize) (c : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => engine.draw.Order.flush_loop0_loop0_loop0.body
      sums n lane c iter1 planes1)
    (iter, planes)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop body 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.flush_loop0_loop0.body
  (sums : Slice (Array Std.U64 4#usize)) (n : Std.Usize) (lane : Std.Usize)
  (phi : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← phi >>> c
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let planes1 ←
        engine.draw.Order.flush_loop0_loop0_loop0
          { start := 0#usize, «end» := n } sums planes n lane c
      ok (cont (iter1, planes1))
    else ok (cont (iter1, planes))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.flush_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (planes : Slice Std.U64)
  (n : Std.Usize) (lane : Std.Usize) (phi : Std.U8) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => engine.draw.Order.flush_loop0_loop0.body sums n
      lane phi iter1 planes1)
    (iter, planes)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop body 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.flush_loop0_loop1.body
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some w =>
    let (a, index_mut_back) ← Slice.index_mut_usize sums w
    let a1 ← Array.update a lane 0#u64
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.flush_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (lane : Std.Usize) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, sums1) => engine.draw.Order.flush_loop0_loop1.body lane iter1
      sums1)
    (iter, sums)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop body 5:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.flush_loop0_loop2_loop0.body
  (sums : Slice (Array Std.U64 4#usize)) (n : Std.Usize) (lane : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some w =>
    let a ← Slice.index_usize sums w
    let i ← Array.index_usize a lane
    let i1 ← c * n
    let i2 ← i1 + w
    let i3 ← Slice.index_usize planes i2
    let i4 ← lift (i3 ^^^ i)
    let s ← Slice.update planes i2 i4
    ok (cont (iter1, s))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop 5:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.flush_loop0_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (planes : Slice Std.U64)
  (n : Std.Usize) (lane : Std.Usize) (c : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => engine.draw.Order.flush_loop0_loop2_loop0.body
      sums n lane c iter1 planes1)
    (iter, planes)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop body 4:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.flush_loop0_loop2.body
  (sums : Slice (Array Std.U64 4#usize)) (n : Std.Usize) (lane : Std.Usize)
  (phi : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← phi >>> c
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let planes1 ←
        engine.draw.Order.flush_loop0_loop2_loop0
          { start := 0#usize, «end» := n } sums planes n lane c
      ok (cont (iter1, planes1))
    else ok (cont (iter1, planes))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop 4:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.flush_loop0_loop2
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (planes : Slice Std.U64)
  (n : Std.Usize) (lane : Std.Usize) (phi : Std.U8) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => engine.draw.Order.flush_loop0_loop2.body sums n
      lane phi iter1 planes1)
    (iter, planes)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop body 6:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.flush_loop0_loop3.body
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some w =>
    let (a, index_mut_back) ← Slice.index_mut_usize sums w
    let a1 ← Array.update a lane 0#u64
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop 6:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.flush_loop0_loop3
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (lane : Std.Usize) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, sums1) => engine.draw.Order.flush_loop0_loop3.body lane iter1
      sums1)
    (iter, sums)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Order.flush_loop0.body
  (self : engine.draw.Order) (step : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize)) × (Slice Std.U64)) ((Slice (Array Std.U64 4#usize)) × (Slice
    Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, planes))
  | some lane =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        4#usize)) self.weights step
    let phi ← Array.index_usize a lane
    let i ← step + 1#usize
    let i1 := alloc.vec.Vec.len self.sets
    if i = i1
    then
      let planes1 ←
        engine.draw.Order.flush_loop0_loop0
          { start := 0#usize, «end» := 8#usize } sums planes n lane phi
      let sums1 ←
        engine.draw.Order.flush_loop0_loop1 { start := 0#usize, «end» := n }
          sums lane
      ok (cont (iter1, sums1, planes1))
    else
      let i2 ← step + 1#usize
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 4#usize)) self.weights i2
      let i3 ← Array.index_usize a1 lane
      if i3 != phi
      then
        let planes1 ←
          engine.draw.Order.flush_loop0_loop2
            { start := 0#usize, «end» := 8#usize } sums planes n lane phi
        let sums1 ←
          engine.draw.Order.flush_loop0_loop3 { start := 0#usize, «end» := n }
            sums lane
        ok (cont (iter1, sums1, planes1))
      else ok (cont (iter1, sums, planes))

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Order.flush_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.draw.Order)
  (step : Std.Usize) (sums : Slice (Array Std.U64 4#usize))
  (planes : Slice Std.U64) (n : Std.Usize) :
  Result ((Slice (Array Std.U64 4#usize)) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, sums1, planes1) => engine.draw.Order.flush_loop0.body self
      step n iter1 sums1 planes1)
    (iter, sums, planes)

/-- [pingo::engine::draw::{pingo::engine::draw::Order}::flush]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.Order.flush
  (self : engine.draw.Order) (step : Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) (planes : Slice Std.U64) :
  Result ((Slice (Array Std.U64 4#usize)) × (Slice Std.U64))
  := do
  let n := Slice.len sums
  engine.draw.Order.flush_loop0 { start := 0#usize, «end» := stream.LANES }
    self step sums planes n

/-- [pingo::engine::draw::{impl core::ops::drop::Drop for pingo::engine::draw::Planes}::drop]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.Planes.Insts.CoreOpsDropDrop.drop
  (self : engine.draw.Planes) : Result engine.draw.Planes := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.planes
  ok { self with planes := v }

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop body 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Planes.draw_loop0_loop0_loop0_loop0.body
  («from» : Std.Usize) (block : Slice (Array Std.U64 4#usize)) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some lane =>
    let a ← Slice.index_usize block w
    let i ← Array.index_usize a lane
    let i1 ← «from» + w
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 4#usize)) sums i1
    let i2 ← Array.index_usize a1 lane
    let i3 ← lift (i2 ^^^ i)
    let a2 ← Array.update a1 lane i3
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Planes.draw_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize)) («from» : Std.Usize)
  (block : Slice (Array Std.U64 4#usize)) (w : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, sums1) => engine.draw.Planes.draw_loop0_loop0_loop0_loop0.body
      «from» block w iter1 sums1)
    (iter, sums)

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop body 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Planes.draw_loop0_loop0_loop0.body
  («from» : Std.Usize) (block : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some w =>
    let sums1 ←
      engine.draw.Planes.draw_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } sums «from» block w
    ok (cont (iter1, sums1))

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Planes.draw_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize)) («from» : Std.Usize)
  (block : Slice (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, sums1) => engine.draw.Planes.draw_loop0_loop0_loop0.body
      «from» block iter1 sums1)
    (iter, sums)

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop body 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Planes.draw_loop0_loop0.body
  (words : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (four : stream.Four) (sums : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × stream.Four × (alloc.vec.Vec (Array Std.U64 4#usize)))
    (stream.Four × (alloc.vec.Vec (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (four, sums))
  | some «from» =>
    let (block, four1) ← stream.Four.block four
    let i ← words - «from»
    let count ← if i < stream.WORDS
                then words - «from»
                else ok stream.WORDS
    let sums1 ←
      engine.draw.Planes.draw_loop0_loop0_loop0
        { start := 0#usize, «end» := count } sums «from» block
    ok (cont (iter1, four1, sums1))

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Planes.draw_loop0_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (words : Std.Usize) (four : stream.Four)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (stream.Four × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, four1, sums1) => engine.draw.Planes.draw_loop0_loop0.body
      words iter1 four1 sums1)
    (iter, four, sums)

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Planes.draw_loop0.body
  (d : params.Derived) (s : Slice Std.Usize) (i : Std.Usize) (s1 : seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize))
  (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 4#usize)) (words : Std.Usize)
  (on : stream.Start) (iter : core.ops.range.Range Std.Usize)
  (four : stream.Four) (sums : alloc.vec.Vec (Array Std.U64 4#usize))
  (planes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four ×
    (alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec Std.U64))
    ((alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, planes))
  | some step =>
    let four1 ←
      engine.draw.Order.start { sets := v, weights := v1 }
        { d, set := s, place := i, seeds := s1, pairs := s2 } step on four
    let iter2 ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := words } stream.WORDS
    let (four2, sums1) ←
      engine.draw.Planes.draw_loop0_loop0 iter2 words four1 sums
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums1)
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut planes)
    let (s5, s6) ←
      engine.draw.Order.flush { sets := v, weights := v1 } step s3 s4
    let planes1 := deref_mut_back1 s6
    let sums2 := deref_mut_back s5
    ok (cont (iter1, four2, sums2, planes1))

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Planes.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (d : params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize))
  (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 4#usize)) (words : Std.Usize)
  (on : stream.Start) (four : stream.Four)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize))
  (planes : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, four1, sums1, planes1) => engine.draw.Planes.draw_loop0.body d
      s i s1 s2 v v1 words on iter1 four1 sums1 planes1)
    (iter, four, sums, planes)

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::draw]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.Planes.draw
  (p : engine.Parts) (order : engine.draw.Order) (label : Str)
  (input : Slice Std.U8) (words : Std.Usize) :
  Result engine.draw.Planes
  := do
  let l ← stream.Label.new label
  let on ← stream.Label.on l input
  let four ← stream.Four.idle
  let a := Array.repeat 4#usize 0#u64
  let sums ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a
      words
  let i ← 8#usize * words
  let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := alloc.vec.Vec.len order.sets
  let (sums1, planes1) ←
    engine.draw.Planes.draw_loop0 { start := 0#usize, «end» := i1 } p.d 
      p.set p.place p.seeds p.pairs order.sets order.weights words on four sums
      planes
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) sums1
  ok { words, planes := planes1 }

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::wire]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Planes.wire_loop.body
  (self : engine.draw.Planes) («at» : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire)
    engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * words
    let i1 ← c + 1#usize
    let i2 ← i1 * words
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i, «end» := i2 }
    let i3 ← c * self.words
    let i4 ← i3 + «at»
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) self.planes { start := i4 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := words }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s2
    let v := index_mut_back s3
    ok (cont (iter1, v))

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::wire]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Planes.wire_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.draw.Planes)
  («at» : Std.Usize) (words : Std.Usize) (out : engine.small.Wire) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, out1) => engine.draw.Planes.wire_loop.body self «at» words
      iter1 out1)
    (iter, out)

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::wire]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.Planes.wire
  (self : engine.draw.Planes) («at» : Std.Usize) (words : Std.Usize) :
  Result engine.small.Wire
  := do
  let out ← engine.small.Wire.zero words
  engine.draw.Planes.wire_loop { start := 0#usize, «end» := 8#usize } self «at»
    words out

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::element]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.Planes.element_loop.body
  (self : engine.draw.Planes) («at» : Std.Usize)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (out : engine.ext.Ext) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × engine.ext.Ext) engine.ext.Ext)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some c =>
    let e ← engine.ext.Ext.double out
    let i ← c * self.words
    let i1 ← i + «at»
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) self.planes { start := i1 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := 4#usize }
    let e1 ← engine.ext.Ext.of_words s1
    let out1 ← engine.ext.Ext.plus e e1
    ok (cont (iter1, out1))

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::element]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.Planes.element_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (self : engine.draw.Planes) («at» : Std.Usize) (out : engine.ext.Ext) :
  Result engine.ext.Ext
  := do
  loop
    (fun (iter1, out1) => engine.draw.Planes.element_loop.body self «at» iter1
      out1)
    (iter, out)

/-- [pingo::engine::draw::{pingo::engine::draw::Planes}::element]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.Planes.element
  (self : engine.draw.Planes) («at» : Std.Usize) : Result engine.ext.Ext := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := 8#usize }
  engine.draw.Planes.element_loop iter self «at» engine.ext.Ext.ZERO

/-- [pingo::engine::draw::bit_label]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.bit_label : Result stream.Label := do
  stream.Label.new seeds.BIT

/-- [pingo::engine::{pingo::engine::Layout}::count]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Layout.count (self : engine.Layout) : Result Std.Usize := do
  self.blocks * self.attempts

/-- [pingo::engine::draw::spread]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.spread_loop0.body
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let w ← engine.small.Wire.zero width
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, out1))

/-- [pingo::engine::draw::spread]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, out1) => engine.draw.spread_loop0.body width iter1 out1)
    (iter, out)

/-- [pingo::engine::draw::spread]: loop body 4:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.spread_loop1_loop0_loop0_loop0.body
  (width : Std.Usize) (c : Std.Usize) (k : Std.Usize) (a : Std.Usize)
  (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← x >>> l
    let i1 ← lift (i &&& 1#u64)
    let i2 ← k % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← params.SCORE_BITS * a
    let i5 ← i4 + l
    let (w, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) out i5
    let i6 ← c * width
    let i7 ← k / 64#usize
    let i8 ← i6 + i7
    let (i9, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        i8
    let i10 ← lift (i9 ||| i3)
    let v := index_mut_back1 i10
    let out1 := index_mut_back v
    ok (cont (iter1, out1))

/-- [pingo::engine::draw::spread]: loop 4:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.spread_loop1_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) (c : Std.Usize) (k : Std.Usize)
  (a : Std.Usize) (x : Std.U64) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, out1) => engine.draw.spread_loop1_loop0_loop0_loop0.body width
      c k a x iter1 out1)
    (iter, out)

/-- [pingo::engine::draw::spread]: loop body 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.spread_loop1_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (planes : Slice Std.U64) (each : Std.Usize)
  (words : Std.Usize) (width : Std.Usize) (c : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some slot =>
    let i2 ← b * i1
    let i3 ← slot / i
    let k ← i2 + i3
    let a ← slot % i
    let i4 ← c * words
    let i5 ← b * each
    let i6 ← i4 + i5
    let i7 ← slot / 4#usize
    let i8 ← i6 + i7
    let i9 ← Slice.index_usize planes i8
    let i10 ← slot % 4#usize
    let i11 ← 16#usize * i10
    let x ← i9 >>> i11
    let out1 ←
      engine.draw.spread_loop1_loop0_loop0_loop0
        { start := 0#usize, «end» := params.SCORE_BITS } width out c k a x
    ok (cont (iter1, out1))

/-- [pingo::engine::draw::spread]: loop 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.spread_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (planes : Slice Std.U64) (each : Std.Usize) (words : Std.Usize)
  (width : Std.Usize) (out : alloc.vec.Vec engine.small.Wire) (c : Std.Usize)
  (b : Std.Usize) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, out1) => engine.draw.spread_loop1_loop0_loop0.body i i1 planes
      each words width c b iter1 out1)
    (iter, out)

/-- [pingo::engine::draw::spread]: loop body 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.spread_loop1_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (planes : Slice Std.U64) (slots : Std.Usize)
  (each : Std.Usize) (words : Std.Usize) (width : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let out1 ←
      engine.draw.spread_loop1_loop0_loop0 { start := 0#usize, «end» := slots }
        i i1 planes each words width out c b
    ok (cont (iter1, out1))

/-- [pingo::engine::draw::spread]: loop 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.spread_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (planes : Slice Std.U64) (slots : Std.Usize) (each : Std.Usize)
  (words : Std.Usize) (width : Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) (c : Std.Usize) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, out1) => engine.draw.spread_loop1_loop0.body i i1 planes slots
      each words width c iter1 out1)
    (iter, out)

/-- [pingo::engine::draw::spread]: loop body 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.spread_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (planes : Slice Std.U64)
  (slots : Std.Usize) (each : Std.Usize) (words : Std.Usize)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      engine.draw.spread_loop1_loop0 { start := 0#usize, «end» := i1 } i i2
        planes slots each words width out c
    ok (cont (iter1, out1))

/-- [pingo::engine::draw::spread]: loop 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.spread_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (planes : Slice Std.U64) (slots : Std.Usize)
  (each : Std.Usize) (words : Std.Usize) (width : Std.Usize)
  (out : alloc.vec.Vec engine.small.Wire) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, out1) => engine.draw.spread_loop1.body i i1 i2 planes slots
      each words width iter1 out1)
    (iter, out)

/-- [pingo::engine::draw::spread]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.spread
  (row : params.Row) (layout : engine.Layout) (planes : Slice Std.U64) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  let slots ← layout.attempts * row.active
  let each ← core.num.Usize.div_ceil slots 4#usize
  let words ← each * layout.blocks
  let i ← engine.Layout.count layout
  let width ← core.num.Usize.div_ceil i 64#usize
  let i1 ← row.active * params.SCORE_BITS
  let out := alloc.vec.Vec.with_capacity engine.small.Wire i1
  let i2 ← row.active * params.SCORE_BITS
  let out1 ←
    engine.draw.spread_loop0 { start := 0#usize, «end» := i2 } width out
  engine.draw.spread_loop1 { start := 0#usize, «end» := 8#usize } row.active
    layout.blocks layout.attempts planes slots each words width out1

/-- [pingo::engine::draw::add_kept]: loop body 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.add_kept_loop0_loop0_loop0.body
  (keep : Slice (Array Std.U64 4#usize)) (marks : Std.Usize) («at» : Std.Usize)
  («from» : Std.Usize) (block : Slice (Array Std.U64 4#usize)) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some lane =>
    let a ← Slice.index_usize block w
    let i ← Array.index_usize a lane
    let i1 ← marks + «from»
    let i2 ← i1 + w
    let a1 ← Slice.index_usize keep i2
    let i3 ← Array.index_usize a1 lane
    let i4 ← lift (i &&& i3)
    let i5 ← «at» + «from»
    let i6 ← i5 + w
    let a2 ← Slice.index_usize sums i6
    let i7 ← Array.index_usize a2 lane
    let i8 ← lift (i7 ^^^ i4)
    let (a3, index_mut_back) ← Slice.index_mut_usize sums i6
    let a4 ← Array.update a3 lane i8
    let s := index_mut_back a4
    ok (cont (iter1, s))

/-- [pingo::engine::draw::add_kept]: loop 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.add_kept_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (keep : Slice (Array Std.U64 4#usize)) (marks : Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) («at» : Std.Usize)
  («from» : Std.Usize) (block : Slice (Array Std.U64 4#usize)) (w : Std.Usize)
  :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, sums1) => engine.draw.add_kept_loop0_loop0_loop0.body keep
      marks «at» «from» block w iter1 sums1)
    (iter, sums)

/-- [pingo::engine::draw::add_kept]: loop body 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.add_kept_loop0_loop0.body
  (keep : Slice (Array Std.U64 4#usize)) (marks : Std.Usize) («at» : Std.Usize)
  («from» : Std.Usize) (block : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some w =>
    let sums1 ←
      engine.draw.add_kept_loop0_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } keep marks sums «at» «from»
        block w
    ok (cont (iter1, sums1))

/-- [pingo::engine::draw::add_kept]: loop 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.add_kept_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (keep : Slice (Array Std.U64 4#usize)) (marks : Std.Usize)
  (sums : Slice (Array Std.U64 4#usize)) («at» : Std.Usize)
  («from» : Std.Usize) (block : Slice (Array Std.U64 4#usize)) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, sums1) => engine.draw.add_kept_loop0_loop0.body keep marks
      «at» «from» block iter1 sums1)
    (iter, sums)

/-- [pingo::engine::draw::add_kept]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.add_kept_loop0.body
  (keep : Slice (Array Std.U64 4#usize)) (marks : Std.Usize) («at» : Std.Usize)
  (each : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (four : stream.Four) (sums : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × stream.Four × (Slice (Array Std.U64 4#usize))) (stream.Four ×
    (Slice (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (four, sums))
  | some «from» =>
    let (block, four1) ← stream.Four.block four
    let i ← each - «from»
    let count ← if i < stream.WORDS
                then each - «from»
                else ok stream.WORDS
    let sums1 ←
      engine.draw.add_kept_loop0_loop0 { start := 0#usize, «end» := count }
        keep marks sums «at» «from» block
    ok (cont (iter1, four1, sums1))

/-- [pingo::engine::draw::add_kept]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.add_kept_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (four : stream.Four) (keep : Slice (Array Std.U64 4#usize))
  (marks : Std.Usize) (sums : Slice (Array Std.U64 4#usize)) («at» : Std.Usize)
  (each : Std.Usize) :
  Result (stream.Four × (Slice (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, four1, sums1) => engine.draw.add_kept_loop0.body keep marks
      «at» each iter1 four1 sums1)
    (iter, four, sums)

/-- [pingo::engine::draw::add_kept]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.add_kept
  (four : stream.Four) (keep : Slice (Array Std.U64 4#usize))
  (marks : Std.Usize) (sums : Slice (Array Std.U64 4#usize)) («at» : Std.Usize)
  (each : Std.Usize) :
  Result (stream.Four × (Slice (Array Std.U64 4#usize)))
  := do
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := each } stream.WORDS
  engine.draw.add_kept_loop0 iter four keep marks sums «at» each

/-- [pingo::engine::draw::kept]: loop body 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.kept_loop0_loop0.body
  (row : params.Row) (u : Std.U32) (lane : Std.Usize) (each : Std.Usize)
  (turn : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (keep : Slice (Array Std.U64 4#usize)) (a : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize)) × Std.Usize) (params.Row × (Slice (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, keep))
  | some slot =>
    let i ← turn + a
    let place ← if i < row.t
                then turn + a
                else do
                     let i1 ← turn + a
                     i1 - row.t
    let i1 ← lift (~~~ u)
    let i2 ← i1 >>> place
    let i3 ← lift (UScalar.cast .U64 i2)
    let lacks ← lift (i3 &&& 1#u64)
    let i4 ← lacks * 65535#u64
    let i5 ← slot % 4#usize
    let i6 ← 16#usize * i5
    let i7 ← i4 <<< i6
    let i8 ← turn * each
    let i9 ← slot / 4#usize
    let i10 ← i8 + i9
    let a1 ← Slice.index_usize keep i10
    let i11 ← Array.index_usize a1 lane
    let i12 ← lift (i11 ||| i7)
    let (a2, index_mut_back) ← Slice.index_mut_usize keep i10
    let (_, index_mut_back1) ← Array.index_mut_usize a2 lane
    let i13 ← a + 1#usize
    if i13 = row.active
    then
      let a3 := index_mut_back1 i12
      let s := index_mut_back a3
      ok (cont (iter1, s, 0#usize))
    else
      let a3 ← a + 1#usize
      let a4 := index_mut_back1 i12
      let s := index_mut_back a4
      ok (cont (iter1, s, a3))

/-- [pingo::engine::draw::kept]: loop 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.kept_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (u : Std.U32)
  (lane : Std.Usize) (keep : Slice (Array Std.U64 4#usize)) (each : Std.Usize)
  (turn : Std.Usize) (a : Std.Usize) :
  Result (params.Row × (Slice (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, keep1, a1) => engine.draw.kept_loop0_loop0.body row u lane
      each turn iter1 keep1 a1)
    (iter, keep, a)

/-- [pingo::engine::draw::kept]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.kept_loop0.body
  (u : Std.U32) (slots : Std.Usize) (lane : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (keep : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × params.Row × (Slice
    (Array Std.U64 4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keep)
  | some turn =>
    let (row1, keep1) ←
      engine.draw.kept_loop0_loop0 { start := 0#usize, «end» := slots } row u
        lane keep each turn 0#usize
    ok (cont (iter1, row1, keep1))

/-- [pingo::engine::draw::kept]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.kept_loop0
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (u : Std.U32)
  (slots : Std.Usize) (lane : Std.Usize) (keep : Slice (Array Std.U64 4#usize))
  (each : Std.Usize) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, row1, keep1) => engine.draw.kept_loop0.body u slots lane each
      iter1 row1 keep1)
    (iter, row, keep)

/-- [pingo::engine::draw::kept]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.kept
  (row : params.Row) (u : Std.U32) (slots : Std.Usize) (lane : Std.Usize)
  (keep : Slice (Array Std.U64 4#usize)) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  let each ← core.num.Usize.div_ceil slots 4#usize
  let i ← params.Row.turns row
  engine.draw.kept_loop0 { start := 0#usize, «end» := i } row u slots lane keep
    each

/-- [pingo::engine::draw::masks]: loop body 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.masks_loop0.body
  (pid : Array Std.U8 64#usize) (label : stream.Label)
  (iter : core.ops.range.Range Std.Usize) (on : alloc.vec.Vec stream.Start) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    stream.Start)) (alloc.vec.Vec stream.Start))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done on)
  | some b =>
    let s ← lift (Array.to_slice pid)
    let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let a ← hash.number b
    let s1 ← lift (Array.to_slice a)
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s1
    let s2 := alloc.vec.Vec.deref input1
    let s3 ← stream.Label.on label s2
    let on1 ← alloc.vec.Vec.push on s3
    ok (cont (iter1, on1))

/-- [pingo::engine::draw::masks]: loop 0:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.masks_loop0
  (iter : core.ops.range.Range Std.Usize) (pid : Array Std.U8 64#usize)
  (label : stream.Label) (on : alloc.vec.Vec stream.Start) :
  Result (alloc.vec.Vec stream.Start)
  := do
  loop
    (fun (iter1, on1) => engine.draw.masks_loop0.body pid label iter1 on1)
    (iter, on)

/-- [pingo::engine::draw::masks]: loop body 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.masks_loop1_loop0.body
  (s : seeds.Seeds) (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (slots : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keep : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (seeds.Seeds × (alloc.vec.Vec (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, keep))
  | some lane =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) v step
    let i9 ← Array.index_usize a lane
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        s.sets i9
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keep)
    let s2 ←
      engine.draw.kept
        {
          t := i,
          n := i1,
          f := i2,
          active := i3,
          dev1 := i4,
          dev2 := i5,
          b := i6,
          level := i7,
          chain := i8
        } i10 slots lane s1
    let keep1 := deref_mut_back s2
    ok (cont (iter1, keep1))

/-- [pingo::engine::draw::masks]: loop 2:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.masks_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (s : seeds.Seeds)
  (v : alloc.vec.Vec (Array Std.Usize 4#usize)) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (slots : Std.Usize) (keep : alloc.vec.Vec (Array Std.U64 4#usize))
  (step : Std.Usize) :
  Result (seeds.Seeds × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, keep1) => engine.draw.masks_loop1_loop0.body s v i i1 i2 i3 i4
      i5 i6 i7 i8 slots step iter1 keep1)
    (iter, keep)

/-- [pingo::engine::draw::masks]: loop body 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.masks_loop1_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (i9 : Std.I64) (i10 : Std.U16) (i11 : Std.U16) (i12 : Std.U16)
  (i13 : Std.I128) (i14 : Std.I128) (i15 : Std.U32) (s : Slice Std.Usize)
  (i16 : Std.Usize) (s1 : seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 4#usize)) (i17 : Std.Usize)
  (i18 : Std.Usize) (i19 : Std.Usize) (i20 : Std.Usize) (i21 : Std.I64)
  (i22 : Std.I64) (i23 : Std.I64) (i24 : Std.I64) (i25 : Std.Usize)
  (each : Std.Usize) (on : alloc.vec.Vec stream.Start)
  (keep : alloc.vec.Vec (Array Std.U64 4#usize)) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize)) (four : stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize)) × stream.Four) ((alloc.vec.Vec (Array Std.U64 4#usize)) ×
    stream.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, four))
  | some b =>
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stream.Start)
        on b
    let four1 ←
      engine.draw.Order.start { sets := v, weights := v1 }
        {
          d :=
            {
              row :=
                {
                  t := i,
                  n := i1,
                  f := i2,
                  active := i3,
                  dev1 := i4,
                  dev2 := i5,
                  b := i6,
                  level := i7,
                  chain := i8
                },
              b := i9,
              low := i10,
              high := i11,
              far := i12,
              half := i13,
              tolerance := i14,
              extra := i15
            },
          set := s,
          place := i16,
          seeds := s1,
          pairs := s2
        } step s3 four
    let s4 := alloc.vec.Vec.deref keep
    let i26 ←
      params.Row.turns
        {
          t := i17,
          n := i18,
          f := i19,
          active := i20,
          dev1 := i21,
          dev2 := i22,
          b := i23,
          level := i24,
          chain := i25
        }
    let i27 ← b % i26
    let i28 ← i27 * each
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let i29 ← b * each
    let (four2, s6) ← engine.draw.add_kept four1 s4 i28 s5 i29 each
    let sums1 := deref_mut_back s6
    ok (cont (iter1, sums1, four2))

/-- [pingo::engine::draw::masks]: loop 3:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.masks_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (i9 : Std.I64) (i10 : Std.U16)
  (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.I128) (i14 : Std.I128)
  (i15 : Std.U32) (s : Slice Std.Usize) (i16 : Std.Usize) (s1 : seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize))
  (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 4#usize)) (i17 : Std.Usize)
  (i18 : Std.Usize) (i19 : Std.Usize) (i20 : Std.Usize) (i21 : Std.I64)
  (i22 : Std.I64) (i23 : Std.I64) (i24 : Std.I64) (i25 : Std.Usize)
  (each : Std.Usize) (sums : alloc.vec.Vec (Array Std.U64 4#usize))
  (on : alloc.vec.Vec stream.Start) (four : stream.Four)
  (keep : alloc.vec.Vec (Array Std.U64 4#usize)) (step : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U64 4#usize)) × stream.Four)
  := do
  loop
    (fun (iter1, sums1, four1) => engine.draw.masks_loop1_loop1.body i i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 s i16 s1 s2 v v1 i17 i18 i19
      i20 i21 i22 i23 i24 i25 each on keep step iter1 sums1 four1)
    (iter, sums, four)

/-- [pingo::engine::draw::masks]: loop body 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.draw.masks_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (i9 : Std.I64) (i10 : Std.U16) (i11 : Std.U16) (i12 : Std.U16)
  (i13 : Std.I128) (i14 : Std.I128) (i15 : Std.U32) (s : Slice Std.Usize)
  (i16 : Std.Usize) (s1 : Slice (Array Std.U8 32#usize))
  (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 4#usize)) (i17 : Std.Usize)
  (i18 : Std.Usize) (i19 : Std.Usize) (i20 : Std.Usize) (i21 : Std.Usize)
  (i22 : Std.I64) (i23 : Std.I64) (i24 : Std.I64) (i25 : Std.I64)
  (i26 : Std.Usize) (slots : Std.Usize) (each : Std.Usize)
  (on : alloc.vec.Vec stream.Start) (iter : core.ops.range.Range Std.Usize)
  (s2 : seeds.Seeds) (sums : alloc.vec.Vec (Array Std.U64 4#usize))
  (planes : alloc.vec.Vec Std.U64) (four : stream.Four)
  (keep : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seeds.Seeds ×
    (alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec Std.U64) ×
    stream.Four × (alloc.vec.Vec (Array Std.U64 4#usize))) ((alloc.vec.Vec
    (Array Std.U64 4#usize)) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, planes))
  | some step =>
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keep)
    let a := Array.repeat 4#usize 0#u64
    let s4 ←
      core.slice.Slice.fill (core.clone.CloneArray 4#usize core.clone.CloneU64)
        s3 a
    let keep1 := deref_mut_back s4
    let (s5, keep2) ←
      engine.draw.masks_loop1_loop0 { start := 0#usize, «end» := stream.LANES }
        s2 v i18 i19 i20 i21 i22 i23 i24 i25 i26 slots keep1 step
    let (sums1, four1) ←
      engine.draw.masks_loop1_loop1 { start := 0#usize, «end» := i17 } i i1 i2
        i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 s i16 s5 s1 v v1 i18 i19
        i20 i21 i22 i23 i24 i25 i26 each sums on four keep2 step
    let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums1)
    let (s7, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut planes)
    let (s8, s9) ←
      engine.draw.Order.flush { sets := v, weights := v1 } step s6 s7
    let planes1 := deref_mut_back2 s9
    let sums2 := deref_mut_back1 s8
    ok (cont (iter1, s5, sums2, planes1, four1, keep2))

/-- [pingo::engine::draw::masks]: loop 1:
    Source: 'glaze/shared/src/engine/draw.rs' -/
@[rust_loop]
def _root_.pingo.engine.draw.masks_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (i9 : Std.I64) (i10 : Std.U16)
  (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.I128) (i14 : Std.I128)
  (i15 : Std.U32) (s : Slice Std.Usize) (i16 : Std.Usize) (s1 : seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize))
  (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 4#usize)) (i17 : Std.Usize)
  (i18 : Std.Usize) (i19 : Std.Usize) (i20 : Std.Usize) (i21 : Std.Usize)
  (i22 : Std.I64) (i23 : Std.I64) (i24 : Std.I64) (i25 : Std.I64)
  (i26 : Std.Usize) (slots : Std.Usize) (each : Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U64 4#usize))
  (planes : alloc.vec.Vec Std.U64) (on : alloc.vec.Vec stream.Start)
  (four : stream.Four) (keep : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result ((alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s3, sums1, planes1, four1, keep1) =>
      engine.draw.masks_loop1.body i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13
      i14 i15 s i16 s2 v v1 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 slots each
      on iter1 s3 sums1 planes1 four1 keep1)
    (iter, s1, sums, planes, four, keep)

/-- [pingo::engine::draw::masks]:
    Source: 'glaze/shared/src/engine/draw.rs' -/
def _root_.pingo.engine.draw.masks
  (p : engine.Parts) (order : engine.draw.Order) (pid : Array Std.U8 64#usize)
  (layout : engine.Layout) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  let label ← engine.draw.bit_label
  let slots ← layout.attempts * p.d.row.active
  let each ← core.num.Usize.div_ceil slots 4#usize
  let words ← each * layout.blocks
  let a := Array.repeat 4#usize 0#u64
  let sums ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a
      words
  let i ← 8#usize * words
  let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let on := alloc.vec.Vec.with_capacity stream.Start layout.blocks
  let four ← stream.Four.idle
  let on1 ←
    engine.draw.masks_loop0 { start := 0#usize, «end» := layout.blocks } pid
      label on
  let a1 := Array.repeat 4#usize 0#u64
  let i1 ← params.Row.turns p.d.row
  let i2 ← each * i1
  let keep ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a1
      i2
  let i3 := alloc.vec.Vec.len order.sets
  let (sums1, planes1) ←
    engine.draw.masks_loop1 { start := 0#usize, «end» := i3 } p.d.row.t
      p.d.row.n p.d.row.f p.d.row.active p.d.row.dev1 p.d.row.dev2 p.d.row.b
      p.d.row.level p.d.row.chain p.d.b p.d.low p.d.high p.d.far p.d.half
      p.d.tolerance p.d.extra p.set p.place p.seeds p.pairs order.sets
      order.weights layout.blocks p.d.row.t p.d.row.n p.d.row.f p.d.row.active
      p.d.row.dev1 p.d.row.dev2 p.d.row.b p.d.row.level p.d.row.chain slots
      each sums planes on1 four keep
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) sums1
  let s := alloc.vec.Vec.deref planes1
  let out ← engine.draw.spread p.d.row layout s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) planes1
  ok out

end pingo
