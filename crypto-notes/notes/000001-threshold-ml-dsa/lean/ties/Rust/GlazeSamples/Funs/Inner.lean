-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamples.Ext
import Rust.GlazeSamples.Funs.Params
import Rust.GlazeSamples.Funs.Wide
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::prefix]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Label.prefix
  (self : inner.Label) : Result glaze_lasting.lanes.Prefix := do
  let (kind, block) ←
    match self.using with
    | inner.Use.Setup => ok (0#u8, 0#usize)
    | inner.Use.Upload => ok (1#u8, 0#usize)
    | inner.Use.Block b => ok (2#u8, b)
  let s ← lift (Array.to_slice self.setup)
  let s1 ← lift (Array.to_slice self.run)
  let i ← lift (UScalar.cast .U8 self.prover)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, kind ]))
  let i1 ← lift (UScalar.cast .U32 block)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s3 ← lift (Array.to_slice a)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  glaze_lasting.lanes.Prefix.new (Rust.toStr "glaze-samples/vector") s4

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop0.body
  (number : Std.Usize) (rank : Std.Usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (heads : Array Std.U64 4#usize)
  (done1 : Array Std.Usize 4#usize) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × (Array Std.Usize 4#usize) × Std.Usize) ((Array Std.U64 4#usize)
    × (Array Std.Usize 4#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (heads, done1, left))
  | some l =>
    let i ← lift (UScalar.cast .U64 number)
    let i1 ← glaze_lasting.lanes.LANES * first
    let i2 ← i1 + l
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i3 <<< 32#i32
    let i5 ← lift (i ||| i4)
    let a ← Array.update heads l i5
    let i6 ← glaze_lasting.lanes.LANES * first
    let i7 ← i6 + l
    let i8 ← if i7 < rank
             then ok 0#usize
             else ok params.DEGREE
    let done2 ← Array.update done1 l i8
    let i9 ← Array.index_usize done2 l
    let i10 ← params.DEGREE - i9
    let left1 ← left + i10
    ok (cont (iter1, a, done2, left1))

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (number : Std.Usize)
  (rank : Std.Usize) (first : Std.Usize) (heads : Array Std.U64 4#usize)
  (done1 : Array Std.Usize 4#usize) (left : Std.Usize) :
  Result ((Array Std.U64 4#usize) × (Array Std.Usize 4#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, heads1, done2, left1) => inner.Label.vector_loop0_loop0.body
      number rank first iter1 heads1 done2 left1)
    (iter, heads, done1, left)

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop body 4:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1_loop0_loop0.body
  (sponges : glaze_lasting.lanes.Sponges 4#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    136#usize)) ((glaze_lasting.lanes.Sponges 4#usize) × (Array Std.U8
    136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sponges, bytes))
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := i, «end» := i2 }
    let a ← Array.index_usize sponges.state w
    let i3 ← Array.index_usize a l
    let a1 ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let bytes1 := index_mut_back s2
    ok (cont (iter1, bytes1))

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop 4:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sponges : glaze_lasting.lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) (l : Std.Usize) :
  Result ((glaze_lasting.lanes.Sponges 4#usize) × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, bytes1) => inner.Label.vector_loop0_loop1_loop0_loop0.body
      sponges l iter1 bytes1)
    (iter, bytes)

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop body 5:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1_loop0_loop1.body
  (bytes : Array Std.U8 136#usize) (first : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (done1 : Array Std.Usize 4#usize) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × (Array Std.Usize 4#usize) × Std.Usize)
    ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × (Array Std.Usize 4#usize) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, done1, left))
  | some j =>
    let i ← wide.BYTES * j
    let i1 ← j + 1#usize
    let i2 ← wide.BYTES * i1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := i, «end» := i2 }
    let x ← wide.number s
    let i3 ← Array.index_usize done1 l
    if i3 < params.DEGREE
    then
      let i4 ← wide.Q2
      let i5 ← moulin_mpc.ring.int192.I192.less x i4
      if i5 != 0#u64
      then
        let i6 ← glaze_lasting.lanes.LANES * first
        let i7 ← i6 + l
        let i8 ← params.DEGREE * i7
        let i9 ← Array.index_usize done1 l
        let i10 ← i8 + i9
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            moulin_mpc.ring.int192.I192) out i10
        let i11 ← Array.index_usize done1 l
        let i12 ← i11 + 1#usize
        let left1 ← left - 1#usize
        let a ← Array.update done1 l i12
        let out1 := index_mut_back x
        ok (cont (iter1, out1, a, left1))
      else ok (cont (iter1, out, done1, left))
    else ok (cont (iter1, out, done1, left))

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop 5:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (bytes : Array Std.U8 136#usize) (first : Std.Usize)
  (done1 : Array Std.Usize 4#usize) (left : Std.Usize) (l : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × (Array Std.Usize
    4#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, done2, left1) =>
      inner.Label.vector_loop0_loop1_loop0_loop1.body bytes first l iter1 out1
      done2 left1)
    (iter, out, done1, left)

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop body 3:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1_loop0.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (sponges : glaze_lasting.lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) (done1 : Array Std.Usize 4#usize)
  (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × (glaze_lasting.lanes.Sponges 4#usize) ×
    (Array Std.U8 136#usize) × (Array Std.Usize 4#usize) × Std.Usize)
    ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × (glaze_lasting.lanes.Sponges
    4#usize) × (Array Std.U8 136#usize) × (Array Std.Usize 4#usize) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sponges, bytes, done1, left))
  | some l =>
    let (sponges1, bytes1) ←
      inner.Label.vector_loop0_loop1_loop0_loop0
        { start := 0#usize, «end» := 17#usize } sponges bytes l
    let (out1, done2, left1) ←
      inner.Label.vector_loop0_loop1_loop0_loop1
        { start := 0#usize, «end» := 6#usize } out bytes1 first done1 left l
    ok (cont (iter1, out1, sponges1, bytes1, done2, left1))

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop 3:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (sponges : glaze_lasting.lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) (first : Std.Usize)
  (done1 : Array Std.Usize 4#usize) (left : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
    (glaze_lasting.lanes.Sponges 4#usize) × (Array Std.U8 136#usize) × (Array
    Std.Usize 4#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, sponges1, bytes1, done2, left1) =>
      inner.Label.vector_loop0_loop1_loop0.body first iter1 out1 sponges1
      bytes1 done2 left1)
    (iter, out, sponges, bytes, done1, left)

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop body 2:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1.body
  (first : Std.Usize) (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (sponges : glaze_lasting.lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) (done1 : Array Std.Usize 4#usize)
  (left : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
    (glaze_lasting.lanes.Sponges 4#usize) × (Array Std.U8 136#usize) × (Array
    Std.Usize 4#usize) × Std.Usize) ((alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × (glaze_lasting.lanes.Sponges 4#usize) ×
    (Array Std.U8 136#usize)))
  := do
  if left > 0#usize
  then
    let (out1, sponges1, bytes1, done2, left1) ←
      inner.Label.vector_loop0_loop1_loop0
        { start := 0#usize, «end» := glaze_lasting.lanes.LANES } out sponges
        bytes first done1 left
    let sponges2 ← glaze_lasting.lanes.Sponges.next sponges1
    ok (cont (out1, sponges2, bytes1, done2, left1))
  else ok (done (out, sponges, bytes))

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop 2:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0_loop1
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (sponges : glaze_lasting.lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) (first : Std.Usize)
  (done1 : Array Std.Usize 4#usize) (left : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
    (glaze_lasting.lanes.Sponges 4#usize) × (Array Std.U8 136#usize))
  := do
  loop
    (fun (out1, sponges1, bytes1, done2, left1) =>
      inner.Label.vector_loop0_loop1.body first out1 sponges1 bytes1 done2
      left1)
    (out, sponges, bytes, done1, left)

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0.body
  (number : Std.Usize) (rank : Std.Usize)
  («prefix» : glaze_lasting.lanes.Prefix)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (sponges : glaze_lasting.lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × (glaze_lasting.lanes.Sponges 4#usize) ×
    (Array Std.U8 136#usize)) (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let heads := Array.repeat 4#usize 0#u64
    let done1 := Array.repeat 4#usize 0#usize
    let (heads1, done2, left) ←
      inner.Label.vector_loop0_loop0
        { start := 0#usize, «end» := glaze_lasting.lanes.LANES } number rank
        first heads done1 0#usize
    let a := Array.repeat 4#usize 0#u64
    let a1 := Array.repeat 4#usize a
    let sponges1 ← glaze_lasting.lanes.Sponges.start sponges «prefix» heads1 a1
    let (out1, sponges2, bytes1) ←
      inner.Label.vector_loop0_loop1 out sponges1 bytes first done2 left
    ok (cont (iter1, out1, sponges2, bytes1))

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.Label.vector_loop0
  (iter : core.ops.range.Range Std.Usize) (number : Std.Usize)
  (rank : Std.Usize) («prefix» : glaze_lasting.lanes.Prefix)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (sponges : glaze_lasting.lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) :
  Result (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  := do
  loop
    (fun (iter1, out1, sponges1, bytes1) => inner.Label.vector_loop0.body
      number rank «prefix» iter1 out1 sponges1 bytes1)
    (iter, out, sponges, bytes)

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Label}::vector]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Label.vector
  (self : inner.Label) (number : Std.Usize) (rank : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  := do
  let «prefix» ← inner.Label.prefix self
  let i ← params.DEGREE * rank
  let out ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO i
  let sponges ← glaze_lasting.lanes.Sponges.empty 4#usize
  let bytes := Array.repeat 136#usize 0#u8
  let i1 ← core.num.Usize.div_ceil rank glaze_lasting.lanes.LANES
  inner.Label.vector_loop0 { start := 0#usize, «end» := i1 } number rank
    «prefix» out sponges bytes

end glaze_lasting_samples
