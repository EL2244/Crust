-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.Extension
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::engine::END_VALUES]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.engine.END_VALUES : Result Std.Usize := 3#usize * extension.DEGREE

/-- [nunatak_stateless::engine::WINDOW_BYTES]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.engine.WINDOW_BYTES : Std.Usize := 12#usize

/-- [nunatak_stateless::engine::HALF]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.engine.HALF : Result Std.U32 := core.num.U32.div_ceil mldsa.ring.Q 2#u32

/-- [nunatak_stateless::engine::point]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.point (party1 : Std.Usize) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 party1)
  ok (core.num.U32.wrapping_add i 1#u32)

/-- [nunatak_stateless::engine::inverse]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.inverse_loop.body
  (result : Std.U32) (base : Std.U32) (e : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if e > 0#u32
  then
    let i ← lift (e &&& 1#u32)
    let result1 ← if i = 1#u32
                  then mldsa.ring.mul result base
                  else ok result
    let base1 ← mldsa.ring.mul base base
    let e1 ← e >>> 1#i32
    ok (cont (result1, base1, e1))
  else ok (done result)

/-- [nunatak_stateless::engine::inverse]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.inverse_loop
  (result : Std.U32) (base : Std.U32) (e : Std.U32) : Result Std.U32 := do
  loop
    (fun (result1, base1, e1) => engine.inverse_loop.body result1 base1 e1)
    (result, base, e)

/-- [nunatak_stateless::engine::inverse]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.inverse (x : Std.U32) : Result Std.U32 := do
  let e ← mldsa.ring.Q - 2#u32
  engine.inverse_loop 1#u32 x e

/-- [nunatak_stateless::engine::weight]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.weight (set : Std.Usize) (party1 : Std.Usize) : Result Std.U32 := do
  let i ← engine.point set
  let i1 ← engine.point party1
  let i2 ← mldsa.ring.sub i i1
  let i3 ← engine.point set
  let i4 ← engine.inverse i3
  mldsa.ring.mul i2 i4

/-- [nunatak_stateless::engine::label]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.label
  (kind : Slice Std.U8) («at» : Array Std.U8 64#usize) (number : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let c ← bytes.Code.new
  let c1 ← bytes.Code.string c kind
  let s ← lift (Array.to_slice «at»)
  let c2 ← bytes.Code.fixed c1 s
  let c3 ← bytes.Code.number c2 number
  ok c3.bytes

/-- [nunatak_stateless::engine::stream]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.stream
  (seed : Array Std.U8 32#usize) (label : Slice Std.U8) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 114#u8, 97#u8, 110#u8, 100#u8 ]))
  let s1 ← oracle.prf seed s label
  let (_, out1) ← nunatak.hash.uniform s1 out
  ok out1

/-- [nunatak_stateless::engine::add_stream]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.add_stream_loop.body
  (values : alloc.vec.Vec Std.U32) (w : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (share : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some i =>
    let i1 ← Slice.index_usize share i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values i
    let i3 ← mldsa.ring.mul w i2
    let i4 ← mldsa.ring.add i1 i3
    let s ← Slice.update share i i4
    ok (cont (iter1, s))

/-- [nunatak_stateless::engine::add_stream]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.add_stream_loop
  (iter : core.ops.range.Range Std.Usize) (share : Slice Std.U32)
  (values : alloc.vec.Vec Std.U32) (w : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, share1) => engine.add_stream_loop.body values w iter1 share1)
    (iter, share)

/-- [nunatak_stateless::engine::add_stream]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.add_stream
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (set : Std.Usize)
  (me : Std.Usize) (label : Slice Std.U8) (share : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len share
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let a ← Array.index_usize seeds set
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
  let s1 ← engine.stream a label s
  let w ← engine.weight set me
  let i1 := Slice.len share
  let values1 := deref_mut_back s1
  let share1 ←
    engine.add_stream_loop { start := 0#usize, «end» := i1 } share values1 w
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) values1
  ok share1

/-- [nunatak_stateless::engine::rand_share]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.rand_share_loop.body
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (label : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (share : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some set =>
    if set != me
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut share)
      let s1 ← engine.add_stream seeds set me label s
      let share1 := deref_mut_back s1
      ok (cont (iter1, share1))
    else ok (cont (iter1, share))

/-- [nunatak_stateless::engine::rand_share]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.rand_share_loop
  (iter : core.ops.range.Range Std.Usize)
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (label : Slice Std.U8) (share : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, share1) => engine.rand_share_loop.body seeds me label iter1
      share1)
    (iter, share)

/-- [nunatak_stateless::engine::rand_share]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.rand_share
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (label : Slice Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let share ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  engine.rand_share_loop { start := 0#usize, «end» := params.PARTIES } seeds me
    label share

/-- [nunatak_stateless::engine::vanishing_share]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.vanishing_share
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  («at» : Std.Usize) (label : Slice Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let share ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  if «at» != me
  then
    if «at» < params.PARTIES
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut share)
      let s1 ← engine.add_stream seeds «at» me label s
      ok (deref_mut_back s1)
    else ok share
  else ok share

/-- [nunatak_stateless::engine::lagrange]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.lagrange_loop.body
  (parties : Slice Std.Usize) (of : Std.Usize) («at» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (top : Std.U32) (bottom : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, bottom))
  | some k =>
    let i ← Slice.index_usize parties k
    if i != of
    then
      let i1 ← Slice.index_usize parties k
      let i2 ← engine.point i1
      let i3 ← mldsa.ring.sub «at» i2
      let top1 ← mldsa.ring.mul top i3
      let i4 ← engine.point of
      let i5 ← Slice.index_usize parties k
      let i6 ← engine.point i5
      let i7 ← mldsa.ring.sub i4 i6
      let bottom1 ← mldsa.ring.mul bottom i7
      ok (cont (iter1, top1, bottom1))
    else ok (cont (iter1, top, bottom))

/-- [nunatak_stateless::engine::lagrange]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.Usize)
  (of : Std.Usize) («at» : Std.U32) (top : Std.U32) (bottom : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, top1, bottom1) => engine.lagrange_loop.body parties of «at»
      iter1 top1 bottom1)
    (iter, top, bottom)

/-- [nunatak_stateless::engine::lagrange]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.lagrange
  (parties : Slice Std.Usize) (of : Std.Usize) («at» : Std.U32) :
  Result Std.U32
  := do
  let i := Slice.len parties
  let (top, bottom) ←
    engine.lagrange_loop { start := 0#usize, «end» := i } parties of «at» 1#u32
      1#u32
  let i1 ← engine.inverse bottom
  mldsa.ring.mul top i1

/-- [nunatak_stateless::engine::add_scaled]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.add_scaled_loop.body
  (w : Std.U32) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize values i
    let i3 ← mldsa.ring.mul w i2
    let i4 ← mldsa.ring.add i1 i3
    let s ← Slice.update out i i4
    ok (cont (iter1, s))

/-- [nunatak_stateless::engine::add_scaled]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) (w : Std.U32)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => engine.add_scaled_loop.body w values iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::add_scaled]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.add_scaled
  (out : Slice Std.U32) (w : Std.U32) (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  engine.add_scaled_loop { start := 0#usize, «end» := i } out w values

/-- [nunatak_stateless::engine::least]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.least (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [nunatak_stateless::engine::interpolate]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.interpolate
  (parties : Slice Std.Usize) (values : Slice (Slice Std.U32)) («at» : Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let k := Slice.len parties
  if k < 2#usize
  then ok (alloc.vec.Vec.new Std.U32)
  else
    if k > 3#usize
    then ok (alloc.vec.Vec.new Std.U32)
    else
      let i := Slice.len values
      if k != i
      then ok (alloc.vec.Vec.new Std.U32)
      else
        let s ← Slice.index_usize values 0#usize
        let _ ← Slice.index_usize values 0#usize
        let i1 := Slice.len s
        let s1 ← Slice.index_usize values 1#usize
        let _ ← Slice.index_usize values 1#usize
        let i2 := Slice.len s1
        let i3 ← engine.least i1 i2
        let i4 ← k - 1#usize
        let s2 ← Slice.index_usize values i4
        let _ ← Slice.index_usize values i4
        let i5 := Slice.len s2
        let n ← engine.least i3 i5
        let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
        let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
        let i6 ← Slice.index_usize parties 0#usize
        let i7 ← engine.lagrange parties i6 «at»
        let s4 ← Slice.index_usize values 0#usize
        let _ ← Slice.index_usize values 0#usize
        let s5 ← engine.add_scaled s3 i7 s4
        let out1 := deref_mut_back s5
        let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out1)
        let i8 ← Slice.index_usize parties 1#usize
        let i9 ← engine.lagrange parties i8 «at»
        let s7 ← Slice.index_usize values 1#usize
        let _ ← Slice.index_usize values 1#usize
        let s8 ← engine.add_scaled s6 i9 s7
        if k = 3#usize
        then
          let out2 := deref_mut_back1 s8
          let (s9, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out2)
          let i10 ← Slice.index_usize parties 2#usize
          let i11 ← engine.lagrange parties i10 «at»
          let s10 ← Slice.index_usize values 2#usize
          let _ ← Slice.index_usize values 2#usize
          let s11 ← engine.add_scaled s9 i11 s10
          ok (deref_mut_back2 s11)
        else ok (deref_mut_back1 s8)

/-- [nunatak_stateless::engine::{impl core::clone::Clone for nunatak_stateless::engine::Window}::clone]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Window.Insts.CoreCloneClone.clone
  (self : engine.Window) : Result engine.Window := do
  ok self

/-- Trait implementation: [nunatak_stateless::engine::{impl core::clone::Clone for nunatak_stateless::engine::Window}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Window.Insts.CoreCloneClone : core.clone.Clone engine.Window := {
  clone := engine.Window.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::engine::{impl core::marker::Copy for nunatak_stateless::engine::Window}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Window.Insts.CoreMarkerCopy : core.marker.Copy engine.Window := {
  cloneInst := engine.Window.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::engine::{impl core::marker::StructuralPartialEq for nunatak_stateless::engine::Window}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Window.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq engine.Window := {
}

/-- [nunatak_stateless::engine::{impl core::cmp::PartialEq<nunatak_stateless::engine::Window> for nunatak_stateless::engine::Window}::eq]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Window.Insts.CoreCmpPartialEqWindow.eq
  (self : engine.Window) (other : engine.Window) : Result Bool := do
  if self.segment = other.segment
  then
    if self.lo = other.lo
    then
      if self.hi = other.hi
      then
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
          self.parties other.parties
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::engine::{impl core::cmp::PartialEq<nunatak_stateless::engine::Window> for nunatak_stateless::engine::Window}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
impl_def engine.Window.Insts.CoreCmpPartialEqWindow : core.cmp.PartialEq
  engine.Window engine.Window := {
  eq := engine.Window.Insts.CoreCmpPartialEqWindow.eq
  ne := core.cmp.PartialEq.ne.trait_default
    engine.Window.Insts.CoreCmpPartialEqWindow
}

/-- [nunatak_stateless::engine::{impl core::cmp::Eq for nunatak_stateless::engine::Window}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Window.Insts.CoreCmpEq.assert_fields_are_eq
  (self : engine.Window) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::engine::{impl core::cmp::Eq for nunatak_stateless::engine::Window}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Window.Insts.CoreCmpEq : core.cmp.Eq engine.Window := {
  partialEqInst := engine.Window.Insts.CoreCmpPartialEqWindow
  assert_fields_are_eq := engine.Window.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Window}::has]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Window.has
  (self : engine.Window) (party1 : Std.Usize) : Result Bool := do
  let i ← Array.index_usize self.parties 0#usize
  if i = party1
  then ok true
  else
    let i1 ← Array.index_usize self.parties 1#usize
    if i1 = party1
    then ok true
    else let i2 ← Array.index_usize self.parties 2#usize
         ok (i2 = party1)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Window}::distinct]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Window.distinct (self : engine.Window) : Result Bool := do
  let i ← Array.index_usize self.parties 0#usize
  if i < params.PARTIES
  then
    let i1 ← Array.index_usize self.parties 1#usize
    if i1 < params.PARTIES
    then
      let i2 ← Array.index_usize self.parties 2#usize
      if i2 < params.PARTIES
      then
        let i3 ← Array.index_usize self.parties 0#usize
        let i4 ← Array.index_usize self.parties 1#usize
        if i3 != i4
        then
          let i5 ← Array.index_usize self.parties 0#usize
          let i6 ← Array.index_usize self.parties 2#usize
          if i5 != i6
          then
            let i7 ← Array.index_usize self.parties 1#usize
            let i8 ← Array.index_usize self.parties 2#usize
            ok (i7 != i8)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [nunatak_stateless::engine::next_segment]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.next_segment_loop.body
  (sizes : Slice Std.Usize) (segment : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len sizes
  if segment < i
  then
    let i1 ← Slice.index_usize sizes segment
    if i1 = 0#usize
    then let segment1 ← segment + 1#usize
         ok (cont segment1)
    else ok (done segment)
  else ok (done segment)

/-- [nunatak_stateless::engine::next_segment]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.next_segment_loop
  (sizes : Slice Std.Usize) (segment : Std.Usize) : Result Std.Usize := do
  loop
    (fun segment1 => engine.next_segment_loop.body sizes segment1)
    segment

/-- [nunatak_stateless::engine::next_segment]:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.next_segment
  (sizes : Slice Std.Usize) («from» : Std.Usize) : Result Std.Usize := do
  engine.next_segment_loop sizes «from»

/-- [nunatak_stateless::engine::covers]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.covers_loop.body
  (windows : Slice engine.Window) (sizes : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (segment : Std.Usize)
  («at» : Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × Bool) (Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (segment, ok1))
  | some k =>
    let w ← Slice.index_usize windows k
    let (iter2, w1, ok2) ←
      if ok1
      then
        let i := Slice.len sizes
        if segment < i
        then
          do
          let (r, b) ←
            if w.segment = segment
            then
              if w.lo = «at»
              then
                do
                let b1 : Bool ←
                  if w.lo < w.hi
                  then engine.Window.distinct w
                  else ok false
                ok (iter1, b1)
              else ok (iter1, false)
            else ok (iter1, false)
          ok (r, w, b)
        else ok (iter1, w, false)
      else ok (iter1, w, false)
    if ok2
    then
      let i ← Slice.index_usize sizes segment
      if w1.hi = i
      then
        let i1 ← segment + 1#usize
        let segment1 ← engine.next_segment sizes i1
        ok (cont (iter2, segment1, 0#usize, true))
      else ok (cont (iter2, segment, w1.hi, true))
    else ok (cont (iter2, segment, w1.hi, false))

/-- [nunatak_stateless::engine::covers]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.covers_loop
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (sizes : Slice Std.Usize) (segment : Std.Usize) («at» : Std.Usize)
  (ok1 : Bool) :
  Result (Std.Usize × Bool)
  := do
  loop
    (fun (iter1, segment1, at1, ok2) => engine.covers_loop.body windows sizes
      iter1 segment1 at1 ok2)
    (iter, segment, «at», ok1)

/-- [nunatak_stateless::engine::covers]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.covers
  (windows : Slice engine.Window) (sizes : Slice Std.Usize) : Result Bool := do
  let segment ← engine.next_segment sizes 0#usize
  let i := Slice.len windows
  let (segment1, ok1) ←
    engine.covers_loop { start := 0#usize, «end» := i } windows sizes segment
      0#usize true
  if ok1
  then let i1 := Slice.len sizes
       ok (segment1 = i1)
  else ok false

/-- [nunatak_stateless::engine::windows_for]: loop body 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.windows_for_loop0_loop0.body
  (active : Slice Std.Usize) (sizes : Slice Std.Usize) (k : Std.Usize)
  (segment : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.Window) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.Window)) (alloc.vec.Vec engine.Window))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize sizes segment
    let i1 ← i * c
    let lo ← i1 / k
    let i2 ← Slice.index_usize sizes segment
    let i3 ← c + 1#usize
    let i4 ← i2 * i3
    let hi ← i4 / k
    if lo < hi
    then
      let i5 ← Slice.index_usize active c
      let i6 ← c + 1#usize
      let i7 ← i6 % k
      let i8 ← Slice.index_usize active i7
      let i9 ← c + 2#usize
      let i10 ← i9 % k
      let i11 ← Slice.index_usize active i10
      let out1 ←
        alloc.vec.Vec.push out
          ({ segment, lo, hi, parties := (Array.make 3#usize [ i5, i8, i11 ]) }
          : engine.Window)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::engine::windows_for]: loop 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.windows_for_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (active : Slice Std.Usize)
  (sizes : Slice Std.Usize) (out : alloc.vec.Vec engine.Window) (k : Std.Usize)
  (segment : Std.Usize) :
  Result (alloc.vec.Vec engine.Window)
  := do
  loop
    (fun (iter1, out1) => engine.windows_for_loop0_loop0.body active sizes k
      segment iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::windows_for]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.windows_for_loop0.body
  (active : Slice Std.Usize) (sizes : Slice Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec engine.Window) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.Window)) (alloc.vec.Vec engine.Window))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some segment =>
    let out1 ←
      engine.windows_for_loop0_loop0 { start := 0#usize, «end» := k } active
        sizes out k segment
    ok (cont (iter1, out1))

/-- [nunatak_stateless::engine::windows_for]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.windows_for_loop0
  (iter : core.ops.range.Range Std.Usize) (active : Slice Std.Usize)
  (sizes : Slice Std.Usize) (out : alloc.vec.Vec engine.Window) (k : Std.Usize)
  :
  Result (alloc.vec.Vec engine.Window)
  := do
  loop
    (fun (iter1, out1) => engine.windows_for_loop0.body active sizes k iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::engine::windows_for]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.windows_for
  (active : Slice Std.Usize) (sizes : Slice Std.Usize) :
  Result (alloc.vec.Vec engine.Window)
  := do
  let k := Slice.len active
  if k < 3#usize
  then ok (alloc.vec.Vec.new engine.Window)
  else
    if k > params.PARTIES
    then ok (alloc.vec.Vec.new engine.Window)
    else
      let i := Slice.len sizes
      engine.windows_for_loop0 { start := 0#usize, «end» := i } active sizes
        (alloc.vec.Vec.new engine.Window) k

/-- [nunatak_stateless::engine::put_windows]: loop body 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.put_windows_loop0_loop0.body
  (w : Slice engine.Window) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let w1 ← Slice.index_usize w k
    let i1 ← Array.index_usize w1.parties i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::engine::put_windows]: loop 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.put_windows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice engine.Window)
  (out : alloc.vec.Vec Std.U8) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.put_windows_loop0_loop0.body w k iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::put_windows]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.put_windows_loop0.body
  (w : Slice engine.Window) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let w1 ← Slice.index_usize w k
    let i ← lift (UScalar.cast .U8 w1.segment)
    let out1 ← alloc.vec.Vec.push out i
    let w2 ← Slice.index_usize w k
    let i1 ← lift (UScalar.cast .U32 w2.lo)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    let w3 ← Slice.index_usize w k
    let i2 ← lift (UScalar.cast .U32 w3.hi)
    let a1 ← lift (core.num.U32.to_le_bytes i2)
    let s1 ← lift (Array.to_slice a1)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    let out4 ←
      engine.put_windows_loop0_loop0 { start := 0#usize, «end» := 3#usize } w
        out3 k
    ok (cont (iter1, out4))

/-- [nunatak_stateless::engine::put_windows]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.put_windows_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice engine.Window)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.put_windows_loop0.body w iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::put_windows]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.put_windows
  (w : Slice engine.Window) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len w
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i2 := Slice.len w
  engine.put_windows_loop0 { start := 0#usize, «end» := i2 } w out1

/-- [nunatak_stateless::engine::number_at]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.number_at
  (b : Slice Std.U8) («at» : Std.Usize) : Result Std.Usize := do
  let i ← Slice.index_usize b «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize b i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize b i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize b i5
  let i7 ←
    lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))
  ok (UScalar.cast .Usize i7)

/-- [nunatak_stateless::engine::read_windows]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.read_windows_loop.body
  (r : bytes.Reader) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.Window) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.Window) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    engine.Window) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, out, ok1))
  | some k =>
    let «at» ← engine.WINDOW_BYTES * k
    let i ← «at» + 9#usize
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← «at» + 10#usize
    let i4 ← Slice.index_usize b i3
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← «at» + 11#usize
    let i7 ← Slice.index_usize b i6
    let i8 ← lift (UScalar.cast .Usize i7)
    let i9 ← Slice.index_usize b «at»
    let i10 ← lift (UScalar.cast .Usize i9)
    let i11 ← «at» + 1#usize
    let i12 ← engine.number_at b i11
    let i13 ← «at» + 5#usize
    let i14 ← engine.number_at b i13
    let (iter2, ok2) ←
      if ok1
      then
        do
        let b1 ←
          engine.Window.distinct
            {
              segment := i10,
              lo := i12,
              hi := i14,
              parties := (Array.make 3#usize [ i2, i5, i8 ])
            }
        let b2 ← if b1
                 then ok (i12 < i14)
                 else ok false
        ok (iter1, b2)
      else ok (iter1, false)
    let out1 ←
      alloc.vec.Vec.push out
        ({
           segment := i10,
           lo := i12,
           hi := i14,
           parties := (Array.make 3#usize [ i2, i5, i8 ])
         } : engine.Window)
    ok (cont (iter2, out1, ok2))

/-- [nunatak_stateless::engine::read_windows]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.read_windows_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader) (b : Slice Std.U8)
  (out : alloc.vec.Vec engine.Window) (ok1 : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec engine.Window) × Bool)
  := do
  loop
    (fun (iter1, out1, ok2) => engine.read_windows_loop.body r b iter1 out1
      ok2)
    (iter, out, ok1)

/-- [nunatak_stateless::engine::read_windows]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.read_windows
  (r : bytes.Reader) (cap : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec engine.Window) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count ← lift (UScalar.cast .Usize val)
    if count > cap
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let i ← core.num.Usize.MAX / engine.WINDOW_BYTES
      if count > i
      then ok (core.result.Result.Err Abort.Malformed, r2)
      else
        let i1 ← engine.WINDOW_BYTES * count
        let (r3, r4) ← bytes.Reader.take r2 i1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let out := alloc.vec.Vec.with_capacity engine.Window count
          let (s, i2, out1, ok1) ←
            engine.read_windows_loop { start := 0#usize, «end» := count } r4
              val1 out true
          if ok1
          then ok (core.result.Result.Ok out1, { bytes := s, «at» := i2 })
          else
            ok (core.result.Result.Err Abort.Malformed,
              { bytes := s, «at» := i2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec engine.Window) (core.convert.FromSame Abort)
              residual
          ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec engine.Window) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::engine::{impl core::ops::drop::Drop for nunatak_stateless::engine::Product}::drop]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Product.Insts.CoreOpsDropDrop.drop
  (self : engine.Product) : Result engine.Product := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.y
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.zero
  ok { x := v, y := v1, mask := v2, zero := v3 }

/-- Trait implementation: [nunatak_stateless::engine::{impl core::ops::drop::Drop for nunatak_stateless::engine::Product}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Product.Insts.CoreOpsDropDrop : core.ops.drop.Drop engine.Product
  := {
  drop := engine.Product.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Product}::size]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Product.size (self : engine.Product) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.x
  let i1 := alloc.vec.Vec.len self.y
  let a ←
    if i < i1
    then ok (alloc.vec.Vec.len self.x)
    else ok (alloc.vec.Vec.len self.y)
  let i2 := alloc.vec.Vec.len self.mask
  let i3 := alloc.vec.Vec.len self.zero
  let b ←
    if i2 < i3
    then ok (alloc.vec.Vec.len self.mask)
    else ok (alloc.vec.Vec.len self.zero)
  if a < b
  then ok a
  else ok b

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Product}::linear]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Product.linear
  (self : engine.Product) («at» : Std.U32) (i : Std.Usize) :
  Result Std.U32
  := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.zero i
  let i2 ← mldsa.ring.mul «at» i1
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.mask i
  mldsa.ring.sub i2 i3

/-- [nunatak_stateless::engine::points]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.points_loop.body
  (p : engine.Product) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p.x i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p.y i
    let i3 ← mldsa.ring.mul i1 i2
    let i4 ← engine.point me
    let i5 ← engine.Product.linear p i4 i
    let i6 ← mldsa.ring.add i3 i5
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [nunatak_stateless::engine::points]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.points_loop
  (iter : core.ops.range.Range Std.Usize) (p : engine.Product) (me : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => engine.points_loop.body p me iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::points]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.points
  (p : engine.Product) (me : Std.Usize) (lo : Std.Usize) (hi : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← engine.Product.size p
  if hi <= i
  then
    let out ←
      engine.points_loop { start := lo, «end» := hi } p me (alloc.vec.Vec.new
        Std.U32)
    let s := alloc.vec.Vec.deref out
    ct.open_slice core.marker.CopyU32 s
    ok out
  else
    let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U32)
    ct.open_slice core.marker.CopyU32 s
    ok (alloc.vec.Vec.new Std.U32)

/-- [nunatak_stateless::engine::open_window]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.open_window
  (w : engine.Window) (points : Array (Slice Std.U32) 3#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice w.parties)
  let s1 ← lift (Array.to_slice points)
  engine.interpolate s s1 0#u32

/-- [nunatak_stateless::engine::coin]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.coin («at» : Array Std.U8 64#usize) : Result extension.Fq16 := do
  let s ← oracle.coin_stream «at»
  let (f, _) ← extension.Fq16.draw s
  ok f

/-- [nunatak_stateless::engine::gamma]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.gamma
  («at» : Array Std.U8 64#usize) (windows : Slice engine.Window) :
  Result ((Array Std.U8 64#usize) × extension.Fq16)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice «at»)
  let code1 ← bytes.Code.fixed c s
  let v ← engine.put_windows windows code1.bytes
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 104#u8, 101#u8, 99#u8, 107#u8 ]))
  let s2 := alloc.vec.Vec.deref v
  let ctx ← oracle.view s1 s2
  let f ← engine.coin ctx
  ok (ctx, f)

/-- [nunatak_stateless::engine::{impl core::clone::Clone for nunatak_stateless::engine::Proof}::clone]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Proof.Insts.CoreCloneClone.clone
  (self : engine.Proof) : Result engine.Proof := do
  let f ← extension.Fq16.Insts.CoreCloneClone.clone self.nu
  let v ←
    alloc.vec.CloneVec.clone extension.Fq16.Insts.CoreCloneClone self.rounds
  ok { nu := f, rounds := v }

/-- Trait implementation: [nunatak_stateless::engine::{impl core::clone::Clone for nunatak_stateless::engine::Proof}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Proof.Insts.CoreCloneClone : core.clone.Clone engine.Proof := {
  clone := engine.Proof.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::engine::{impl core::marker::StructuralPartialEq for nunatak_stateless::engine::Proof}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Proof.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq engine.Proof := {
}

/-- [nunatak_stateless::engine::{impl core::cmp::PartialEq<nunatak_stateless::engine::Proof> for nunatak_stateless::engine::Proof}::eq]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Proof.Insts.CoreCmpPartialEqProof.eq
  (self : engine.Proof) (other : engine.Proof) : Result Bool := do
  let b ← extension.Fq16.Insts.CoreCmpPartialEqFq16.eq self.nu other.nu
  if b
  then
    alloc.vec.partial_eq.PartialEqVec.eq
      extension.Fq16.Insts.CoreCmpPartialEqFq16 self.rounds other.rounds
  else ok false

/-- Trait implementation: [nunatak_stateless::engine::{impl core::cmp::PartialEq<nunatak_stateless::engine::Proof> for nunatak_stateless::engine::Proof}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
impl_def engine.Proof.Insts.CoreCmpPartialEqProof : core.cmp.PartialEq
  engine.Proof engine.Proof := {
  eq := engine.Proof.Insts.CoreCmpPartialEqProof.eq
  ne := core.cmp.PartialEq.ne.trait_default
    engine.Proof.Insts.CoreCmpPartialEqProof
}

/-- [nunatak_stateless::engine::{impl core::cmp::Eq for nunatak_stateless::engine::Proof}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Proof.Insts.CoreCmpEq.assert_fields_are_eq
  (self : engine.Proof) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::engine::{impl core::cmp::Eq for nunatak_stateless::engine::Proof}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Proof.Insts.CoreCmpEq : core.cmp.Eq engine.Proof := {
  partialEqInst := engine.Proof.Insts.CoreCmpPartialEqProof
  assert_fields_are_eq := engine.Proof.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::put]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Proof.put_loop.body
  (v : alloc.vec.Vec extension.Fq16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v k
    let out1 ← extension.Fq16.put f out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::put]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Proof.put_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec extension.Fq16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.Proof.put_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::put]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Proof.put
  (self : engine.Proof) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← extension.Fq16.put self.nu out
  let i := alloc.vec.Vec.len self.rounds
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let i2 := alloc.vec.Vec.len self.rounds
  engine.Proof.put_loop { start := 0#usize, «end» := i2 } self.rounds out2

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::read]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Proof.read_loop0.body
  (nu : extension.Fq16) (iter : core.ops.range.Range Std.Usize)
  (r : bytes.Reader) (rounds : alloc.vec.Vec extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec extension.Fq16)) ((core.result.Result engine.Proof Abort) ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok { nu, rounds }, r))
  | some _ =>
    let (r1, r2) ← extension.Fq16.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let rounds1 ← alloc.vec.Vec.push rounds val
      ok (cont (iter1, r2, rounds1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          engine.Proof (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::read]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Proof.read_loop0
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (nu : extension.Fq16) (rounds : alloc.vec.Vec extension.Fq16) :
  Result ((core.result.Result engine.Proof Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, rounds1) => engine.Proof.read_loop0.body nu iter1 r1
      rounds1)
    (iter, r, rounds)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::read]: loop body 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Proof.read_loop1.body
  (nu : extension.Fq16) (iter : core.ops.range.Range Std.Usize)
  (r : bytes.Reader) (rounds : alloc.vec.Vec extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec extension.Fq16)) ((core.result.Result engine.Proof Abort) ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok { nu, rounds }, r))
  | some _ =>
    let (r1, r2) ← extension.Fq16.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let rounds1 ← alloc.vec.Vec.push rounds val
      ok (cont (iter1, r2, rounds1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          engine.Proof (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::read]: loop 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Proof.read_loop1
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (nu : extension.Fq16) (rounds : alloc.vec.Vec extension.Fq16) :
  Result ((core.result.Result engine.Proof Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, rounds1) => engine.Proof.read_loop1.body nu iter1 r1
      rounds1)
    (iter, r, rounds)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Proof}::read]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Proof.read
  (r : bytes.Reader) (cap : Std.Usize) :
  Result ((core.result.Result engine.Proof Abort) × bytes.Reader)
  := do
  let (r1, r2) ← extension.Fq16.read r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.byte r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let count ← lift (UScalar.cast .Usize val1)
      if count > 2#usize
      then
        let i ← count - 1#usize
        let i1 ← i / 2#usize
        if i1 > cap
        then ok (core.result.Result.Err Abort.Malformed, r4)
        else
          let rounds := alloc.vec.Vec.with_capacity extension.Fq16 count
          engine.Proof.read_loop0 { start := 0#usize, «end» := count } r4 val
            rounds
      else
        let rounds := alloc.vec.Vec.with_capacity extension.Fq16 count
        engine.Proof.read_loop1 { start := 0#usize, «end» := count } r4 val
          rounds
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          engine.Proof (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.Proof (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::engine::claims_of]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.claims_of_loop.body
  (windows : Slice engine.Window) (prover : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some k =>
    let w ← Slice.index_usize windows k
    let b ← engine.Window.has w prover
    if b
    then
      let w1 ← Slice.index_usize windows k
      let w2 ← Slice.index_usize windows k
      if w1.lo < w2.hi
      then
        let w3 ← Slice.index_usize windows k
        let w4 ← Slice.index_usize windows k
        let i ← w3.hi - w4.lo
        let n1 ← lift (core.num.Usize.saturating_add n i)
        ok (cont (iter1, n1))
      else ok (cont (iter1, n))
    else ok (cont (iter1, n))

/-- [nunatak_stateless::engine::claims_of]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.claims_of_loop
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (prover : Std.Usize) (n : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, n1) => engine.claims_of_loop.body windows prover iter1 n1)
    (iter, n)

/-- [nunatak_stateless::engine::claims_of]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.claims_of
  (windows : Slice engine.Window) (prover : Std.Usize) : Result Std.Usize := do
  let i := Slice.len windows
  engine.claims_of_loop { start := 0#usize, «end» := i } windows prover 0#usize

/-- [nunatak_stateless::engine::levels]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.levels_loop.body
  (n : Std.Usize) (c : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if c < 40#usize
  then
    let i ← 1#usize <<< c
    if i < n
    then let c1 ← c + 1#usize
         ok (cont c1)
    else ok (done c)
  else ok (done c)

/-- [nunatak_stateless::engine::levels]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.levels_loop (n : Std.Usize) (c : Std.Usize) : Result Std.Usize := do
  loop
    (fun c1 => engine.levels_loop.body n c1)
    c

/-- [nunatak_stateless::engine::levels]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.levels
  (windows : Slice engine.Window) (prover : Std.Usize) : Result Std.Usize := do
  let n ← engine.claims_of windows prover
  engine.levels_loop n 1#usize

/-- [nunatak_stateless::engine::sizes_of]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.sizes_of_loop.body
  (products : Slice engine.Product) (iter : core.ops.range.Range Std.Usize)
  (sizes : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sizes)
  | some s =>
    let p ← Slice.index_usize products s
    let i ← engine.Product.size p
    let sizes1 ← alloc.vec.Vec.push sizes i
    ok (cont (iter1, sizes1))

/-- [nunatak_stateless::engine::sizes_of]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.sizes_of_loop
  (iter : core.ops.range.Range Std.Usize) (products : Slice engine.Product)
  (sizes : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, sizes1) => engine.sizes_of_loop.body products iter1 sizes1)
    (iter, sizes)

/-- [nunatak_stateless::engine::sizes_of]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.sizes_of
  (products : Slice engine.Product) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len products
  let sizes := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len products
  engine.sizes_of_loop { start := 0#usize, «end» := i1 } products sizes

/-- [nunatak_stateless::engine::{impl core::ops::drop::Drop for nunatak_stateless::engine::Claims}::drop]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Claims.Insts.CoreOpsDropDrop.drop
  (self : engine.Claims) : Result engine.Claims := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      extension.Fq16.Insts.ZeroizeDefaultIsZeroes) self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      extension.Fq16.Insts.ZeroizeDefaultIsZeroes) self.y
  let f ←
    zeroize.Zeroize.Blanket.zeroize extension.Fq16.Insts.ZeroizeDefaultIsZeroes
      self.linear
  ok { x := v, y := v1, linear := f }

/-- Trait implementation: [nunatak_stateless::engine::{impl core::ops::drop::Drop for nunatak_stateless::engine::Claims}]
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.Claims.Insts.CoreOpsDropDrop : core.ops.drop.Drop engine.Claims := {
  drop := engine.Claims.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::window]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Claims.window_loop.body
  (prover : Std.Usize) (gamma : extension.Fq16) (p : engine.Product)
  (lagrange : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : engine.Claims) (mine : Bool) (power : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Claims × Bool
    × extension.Fq16) (extension.Fq16 × engine.Claims))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (power, self))
  | some i =>
    let power1 ← extension.Fq16.mul power gamma
    if mine
    then
      let weight ← extension.Fq16.scale power1 lagrange
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) 
          p.x i
      let f ← extension.Fq16.scale weight i1
      let v ← alloc.vec.Vec.push self.x f
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) 
          p.y i
      let f1 ← extension.Fq16.base i2
      let v1 ← alloc.vec.Vec.push self.y f1
      let i3 ← engine.point prover
      let i4 ← engine.Product.linear p i3 i
      let f2 ← extension.Fq16.scale weight i4
      let f3 ← extension.Fq16.add self.linear f2
      ok (cont (iter1, { x := v, y := v1, linear := f3 }, true, power1))
    else ok (cont (iter1, self, false, power1))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::window]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Claims.window_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.Claims)
  (prover : Std.Usize) (gamma : extension.Fq16) (p : engine.Product)
  (mine : Bool) (lagrange : Std.U32) (power : extension.Fq16) :
  Result (extension.Fq16 × engine.Claims)
  := do
  loop
    (fun (iter1, self1, mine1, power1) => engine.Claims.window_loop.body prover
      gamma p lagrange iter1 self1 mine1 power1)
    (iter, self, mine, power)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::window]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Claims.window
  (self : engine.Claims) (prover : Std.Usize) (gamma : extension.Fq16)
  (before : extension.Fq16) (w : engine.Window) (p : engine.Product) :
  Result (extension.Fq16 × engine.Claims)
  := do
  let mine ← engine.Window.has w prover
  let s ← lift (Array.to_slice w.parties)
  let lagrange ← engine.lagrange s prover 0#u32
  engine.Claims.window_loop { start := w.lo, «end» := w.hi } self prover gamma
    p mine lagrange before

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::gather]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Claims.gather_loop0.body
  (prover : Std.Usize) (gamma : extension.Fq16) (windows : Slice engine.Window)
  (products : Slice engine.Product) (iter : core.ops.range.Range Std.Usize)
  (c : engine.Claims) (power : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Claims ×
    extension.Fq16) engine.Claims)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some k =>
    let w ← Slice.index_usize windows k
    let w1 ← Slice.index_usize windows k
    let p ← Slice.index_usize products w1.segment
    let (power1, c1) ← engine.Claims.window c prover gamma power w p
    ok (cont (iter1, c1, power1))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::gather]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Claims.gather_loop0
  (iter : core.ops.range.Range Std.Usize) (prover : Std.Usize)
  (gamma : extension.Fq16) (windows : Slice engine.Window)
  (products : Slice engine.Product) (c : engine.Claims)
  (power : extension.Fq16) :
  Result engine.Claims
  := do
  loop
    (fun (iter1, c1, power1) => engine.Claims.gather_loop0.body prover gamma
      windows products iter1 c1 power1)
    (iter, c, power)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::gather]: loop body 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Claims.gather_loop1.body
  (size : Std.Usize) (c : engine.Claims) :
  Result (ControlFlow engine.Claims ((alloc.vec.Vec extension.Fq16) ×
    (alloc.vec.Vec extension.Fq16) × extension.Fq16))
  := do
  let i := alloc.vec.Vec.len c.x
  if i < size
  then
    let v ← alloc.vec.Vec.push c.x extension.Fq16.ZERO
    let v1 ← alloc.vec.Vec.push c.y extension.Fq16.ZERO
    ok (cont { c with x := v, y := v1 })
  else ok (done (c.x, c.y, c.linear))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::gather]: loop 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Claims.gather_loop1
  (size : Std.Usize) (c : engine.Claims) :
  Result ((alloc.vec.Vec extension.Fq16) × (alloc.vec.Vec extension.Fq16) ×
    extension.Fq16)
  := do
  loop
    (fun c1 => engine.Claims.gather_loop1.body size c1)
    c

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::gather]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Claims.gather
  (prover : Std.Usize) (gamma : extension.Fq16) (windows : Slice engine.Window)
  (products : Slice engine.Product) :
  Result engine.Claims
  := do
  let i ← engine.levels windows prover
  let size ← 1#usize <<< i
  let v := alloc.vec.Vec.with_capacity extension.Fq16 size
  let v1 := alloc.vec.Vec.with_capacity extension.Fq16 size
  let i1 := Slice.len windows
  let c ←
    engine.Claims.gather_loop0 { start := 0#usize, «end» := i1 } prover gamma
      windows products { x := v, y := v1, linear := extension.Fq16.ZERO }
      extension.Fq16.ONE
  let (v2, v3, f) ← engine.Claims.gather_loop1 size c
  ok { x := v2, y := v3, linear := f }

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::sum]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Claims.sum_loop.body
  (v : alloc.vec.Vec extension.Fq16) (v1 : alloc.vec.Vec extension.Fq16)
  (iter : core.ops.range.Range Std.Usize) (s : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16)
    extension.Fq16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v1 i
    let i1 ← Array.index_usize f1 0#usize
    let f2 ← extension.Fq16.scale f i1
    let s1 ← extension.Fq16.add s f2
    ok (cont (iter1, s1))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::sum]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Claims.sum_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec extension.Fq16)
  (v1 : alloc.vec.Vec extension.Fq16) (s : extension.Fq16) :
  Result extension.Fq16
  := do
  loop
    (fun (iter1, s1) => engine.Claims.sum_loop.body v v1 iter1 s1)
    (iter, s)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::sum]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Claims.sum (self : engine.Claims) : Result extension.Fq16 := do
  let i := alloc.vec.Vec.len self.x
  engine.Claims.sum_loop { start := 0#usize, «end» := i } self.x self.y
    self.linear

/-- [nunatak_stateless::engine::at_two]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.at_two
  (a : extension.Fq16) (b : extension.Fq16) : Result extension.Fq16 := do
  let f ← extension.Fq16.add b b
  extension.Fq16.sub f a

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::level]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.Claims.level_loop.body
  (v : alloc.vec.Vec extension.Fq16) (v1 : alloc.vec.Vec extension.Fq16)
  (half : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (at0 : extension.Fq16) (at2 : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    extension.Fq16) (extension.Fq16 × extension.Fq16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (at0, at2))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v1 i
    let f2 ← extension.Fq16.mul f f1
    let at01 ← extension.Fq16.add at0 f2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i
    let i1 ← half + i
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i1
    let f5 ← engine.at_two f3 f4
    let f6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v1 i
    let i2 ← half + i
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v1 i2
    let f8 ← engine.at_two f6 f7
    let f9 ← extension.Fq16.mul f5 f8
    let at21 ← extension.Fq16.add at2 f9
    ok (cont (iter1, at01, at21))

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::level]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.Claims.level_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec extension.Fq16)
  (v1 : alloc.vec.Vec extension.Fq16) (half : Std.Usize) (at0 : extension.Fq16)
  (at2 : extension.Fq16) :
  Result (extension.Fq16 × extension.Fq16)
  := do
  loop
    (fun (iter1, at01, at21) => engine.Claims.level_loop.body v v1 half iter1
      at01 at21)
    (iter, at0, at2)

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::level]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Claims.level
  (self : engine.Claims) : Result (extension.Fq16 × extension.Fq16) := do
  let i := alloc.vec.Vec.len self.x
  let half ← i / 2#usize
  engine.Claims.level_loop { start := 0#usize, «end» := half } self.x 
    self.y half extension.Fq16.ZERO extension.Fq16.ZERO

/-- [nunatak_stateless::engine::line]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.line
  (a : extension.Fq16) (b : extension.Fq16) (r : extension.Fq16) :
  Result extension.Fq16
  := do
  let f ← extension.Fq16.sub b a
  let f1 ← extension.Fq16.mul r f
  extension.Fq16.add a f1

/-- [nunatak_stateless::engine::fold]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.fold_loop.body
  (r : extension.Fq16) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    extension.Fq16)) (alloc.vec.Vec extension.Fq16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i
    let i1 ← half + i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i1
    let f2 ← engine.line f f1 r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i
    let v1 := index_mut_back f2
    let i2 ← half + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v1 i2
    let v2 := index_mut_back1 extension.Fq16.ZERO
    ok (cont (iter1, v2))

/-- [nunatak_stateless::engine::fold]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.fold_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec extension.Fq16)
  (r : extension.Fq16) (half : Std.Usize) :
  Result (alloc.vec.Vec extension.Fq16)
  := do
  loop
    (fun (iter1, v1) => engine.fold_loop.body r half iter1 v1)
    (iter, v)

/-- [nunatak_stateless::engine::fold]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.fold
  (v : alloc.vec.Vec extension.Fq16) (r : extension.Fq16) :
  Result (alloc.vec.Vec extension.Fq16)
  := do
  let i := alloc.vec.Vec.len v
  let half ← i / 2#usize
  let v1 ← engine.fold_loop { start := 0#usize, «end» := half } v r half
  alloc.vec.Vec.truncate Global v1 half

/-- [nunatak_stateless::engine::{nunatak_stateless::engine::Claims}::fold]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.Claims.fold
  (self : engine.Claims) (r : extension.Fq16) : Result engine.Claims := do
  let v ← engine.fold self.x r
  let v1 ← engine.fold self.y r
  ok { self with x := v, y := v1 }

/-- [nunatak_stateless::engine::quad]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.quad
  (g0 : extension.Fq16) (g1 : extension.Fq16) (g2 : extension.Fq16)
  (r : extension.Fq16) :
  Result extension.Fq16
  := do
  let r1 ← extension.Fq16.sub r extension.Fq16.ONE
  let f ← extension.Fq16.base 2#u32
  let r2 ← extension.Fq16.sub r f
  let f1 ← extension.Fq16.mul r1 r2
  let f2 ← extension.Fq16.mul f1 g0
  let f3 ← extension.Fq16.mul r r1
  let f4 ← extension.Fq16.mul f3 g2
  let f5 ← extension.Fq16.add f2 f4
  let i ← engine.HALF
  let outer ← extension.Fq16.scale f5 i
  let f6 ← extension.Fq16.mul r r2
  let f7 ← extension.Fq16.mul f6 g1
  extension.Fq16.sub outer f7

/-- [nunatak_stateless::engine::elements]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.elements_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    extension.Fq16)) (alloc.vec.Vec extension.Fq16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← extension.DEGREE * k
    let i1 ← extension.DEGREE * k
    let i2 ← i1 + extension.DEGREE
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        values { start := i, «end» := i2 }
    let f ← extension.Fq16.from_values s
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [nunatak_stateless::engine::elements]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.elements_loop
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec extension.Fq16) :
  Result (alloc.vec.Vec extension.Fq16)
  := do
  loop
    (fun (iter1, out1) => engine.elements_loop.body values iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::elements]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.elements
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec extension.Fq16)
  := do
  let i := alloc.vec.Vec.len values
  let i1 ← i / extension.DEGREE
  let out := alloc.vec.Vec.with_capacity extension.Fq16 i1
  let i2 := alloc.vec.Vec.len values
  let i3 ← i2 / extension.DEGREE
  let out1 ← engine.elements_loop { start := 0#usize, «end» := i3 } values out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) values
  ok out1

/-- [nunatak_stateless::engine::masks]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.masks
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (prover : Std.Usize) (ctx : Array Std.U8 64#usize) (c : Std.Usize) :
  Result (alloc.vec.Vec extension.Fq16)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8 ]))
  let i ← lift (UScalar.cast .U32 prover)
  let v ← engine.label s ctx i
  let s1 := alloc.vec.Vec.deref v
  let i1 ← 2#usize * c
  let i2 ← i1 + 4#usize
  let i3 ← extension.DEGREE * i2
  let v1 ← engine.rand_share seeds me s1 i3
  engine.elements v1

/-- [nunatak_stateless::engine::chain_start]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.chain_start
  (ctx : Array Std.U8 64#usize) (prover : Std.Usize) (nu : extension.Fq16) :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice ctx)
  let c1 ← bytes.Code.fixed c s
  let i ← lift (UScalar.cast .U32 prover)
  let code1 ← bytes.Code.number c1 i
  let v ← extension.Fq16.put nu code1.bytes
  let s1 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 115#u8, 116#u8, 97#u8,
        114#u8, 116#u8
        ]))
  let s2 := alloc.vec.Vec.deref v
  oracle.view s1 s2

/-- [nunatak_stateless::engine::chain_next]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.chain_next
  (chain : Array Std.U8 64#usize) (at0 : extension.Fq16) (at2 : extension.Fq16)
  :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice chain)
  let code1 ← bytes.Code.fixed c s
  let v ← extension.Fq16.put at0 code1.bytes
  let v1 ← extension.Fq16.put at2 v
  let s1 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 108#u8, 101#u8, 118#u8,
        101#u8, 108#u8
        ]))
  let s2 := alloc.vec.Vec.deref v1
  oracle.view s1 s2

/-- [nunatak_stateless::engine::challenges]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.challenges_loop.body
  (v : alloc.vec.Vec extension.Fq16) (iter : core.ops.range.Range Std.Usize)
  (chain : Array Std.U8 64#usize) (out : alloc.vec.Vec extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × (alloc.vec.Vec extension.Fq16)) (alloc.vec.Vec extension.Fq16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← 2#usize * k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i
    let i1 ← 2#usize * k
    let i2 ← i1 + 1#usize
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i2
    let chain1 ← engine.chain_next chain f f1
    let f2 ← engine.coin chain1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, chain1, out1))

/-- [nunatak_stateless::engine::challenges]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.challenges_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec extension.Fq16)
  (chain : Array Std.U8 64#usize) (out : alloc.vec.Vec extension.Fq16) :
  Result (alloc.vec.Vec extension.Fq16)
  := do
  loop
    (fun (iter1, chain1, out1) => engine.challenges_loop.body v iter1 chain1
      out1)
    (iter, chain, out)

/-- [nunatak_stateless::engine::challenges]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.challenges
  (ctx : Array Std.U8 64#usize) (prover : Std.Usize) (proof : engine.Proof) :
  Result (alloc.vec.Vec extension.Fq16)
  := do
  let chain ← engine.chain_start ctx prover proof.nu
  let i := alloc.vec.Vec.len proof.rounds
  let i1 ← i / 2#usize
  let out := alloc.vec.Vec.with_capacity extension.Fq16 i1
  let i2 := alloc.vec.Vec.len proof.rounds
  let i3 ← i2 / 2#usize
  engine.challenges_loop { start := 0#usize, «end» := i3 } proof.rounds chain
    out

/-- [nunatak_stateless::engine::sumcheck]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.sumcheck_loop.body
  (mask : alloc.vec.Vec extension.Fq16) (iter : core.ops.range.Range Std.Usize)
  (claims : engine.Claims) (chain : Array Std.U8 64#usize)
  (rounds : alloc.vec.Vec extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Claims ×
    (Array Std.U8 64#usize) × (alloc.vec.Vec extension.Fq16)) (engine.Claims ×
    (alloc.vec.Vec extension.Fq16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claims, rounds))
  | some k =>
    let (at0, at2) ← engine.Claims.level claims
    let i ← 2#usize * k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) mask i
    let f1 ← extension.Fq16.sub at0 f
    let f2 ← ct.open extension.Fq16.Insts.CoreMarkerCopy f1
    let rounds1 ← alloc.vec.Vec.push rounds f2
    let i1 ← 2#usize * k
    let i2 ← i1 + 1#usize
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) mask i2
    let f4 ← extension.Fq16.sub at2 f3
    let f5 ← ct.open extension.Fq16.Insts.CoreMarkerCopy f4
    let rounds2 ← alloc.vec.Vec.push rounds1 f5
    let i3 ← 2#usize * k
    let f6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) rounds2 i3
    let i4 ← 2#usize * k
    let i5 ← i4 + 1#usize
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) rounds2 i5
    let chain1 ← engine.chain_next chain f6 f7
    let f8 ← engine.coin chain1
    let claims1 ← engine.Claims.fold claims f8
    ok (cont (iter1, claims1, chain1, rounds2))

/-- [nunatak_stateless::engine::sumcheck]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.sumcheck_loop
  (iter : core.ops.range.Range Std.Usize) (claims : engine.Claims)
  (mask : alloc.vec.Vec extension.Fq16) (chain : Array Std.U8 64#usize)
  (rounds : alloc.vec.Vec extension.Fq16) :
  Result (engine.Claims × (alloc.vec.Vec extension.Fq16))
  := do
  loop
    (fun (iter1, claims1, chain1, rounds1) => engine.sumcheck_loop.body mask
      iter1 claims1 chain1 rounds1)
    (iter, claims, chain, rounds)

/-- [nunatak_stateless::engine::sumcheck]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.sumcheck
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (ctx : Array Std.U8 64#usize) (claims : engine.Claims) (nu : extension.Fq16)
  :
  Result engine.Proof
  := do
  let i := alloc.vec.Vec.len claims.x
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← core.num.U64.trailing_zeros i1
  let c ← lift (UScalar.cast .Usize i2)
  let mask ← engine.masks seeds me me ctx c
  let chain ← engine.chain_start ctx me nu
  let i3 ← 2#usize * c
  let i4 ← i3 + 2#usize
  let rounds := alloc.vec.Vec.with_capacity extension.Fq16 i4
  let (claims1, rounds1) ←
    engine.sumcheck_loop { start := 0#usize, «end» := c } claims mask chain
      rounds
  let i5 ← 2#usize * c
  let i6 ← i5 + 2#usize
  let alpha ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      mask i6
  let i7 ← 2#usize * c
  let i8 ← i7 + 3#usize
  let beta ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      mask i8
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      claims1.x 0#usize
  let f1 ← engine.at_two alpha f
  let f2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      claims1.y 0#usize
  let f3 ← engine.at_two beta f2
  let at2 ← extension.Fq16.mul f1 f3
  let f4 ← extension.Fq16.mul alpha beta
  let i9 ← 2#usize * c
  let f5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      mask i9
  let f6 ← extension.Fq16.sub f4 f5
  let f7 ← ct.open extension.Fq16.Insts.CoreMarkerCopy f6
  let rounds2 ← alloc.vec.Vec.push rounds1 f7
  let i10 ← 2#usize * c
  let i11 ← i10 + 1#usize
  let f8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      mask i11
  let f9 ← extension.Fq16.sub at2 f8
  let f10 ← ct.open extension.Fq16.Insts.CoreMarkerCopy f9
  let rounds3 ← alloc.vec.Vec.push rounds2 f10
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      extension.Fq16.Insts.ZeroizeDefaultIsZeroes) mask
  ok { nu, rounds := rounds3 }

/-- [nunatak_stateless::engine::prove]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.prove
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (ctx : Array Std.U8 64#usize) (gamma : extension.Fq16)
  (windows : Slice engine.Window) (products : Slice engine.Product) :
  Result engine.Proof
  := do
  let v ← engine.sizes_of products
  let s := alloc.vec.Vec.deref v
  let b ← engine.covers windows s
  if b
  then
    let claims ← engine.Claims.gather me gamma windows products
    let f ← engine.Claims.sum claims
    let nu ← ct.open extension.Fq16.Insts.CoreMarkerCopy f
    engine.sumcheck seeds me ctx claims nu
  else
    ok
      { nu := extension.Fq16.ZERO, rounds := (alloc.vec.Vec.new extension.Fq16)
      }

/-- [nunatak_stateless::engine::weighted]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.weighted_loop.body
  (gamma : extension.Fq16) (values : Slice Std.U32) (lo : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (power : extension.Fq16)
  (sum : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    extension.Fq16) (extension.Fq16 × extension.Fq16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, power))
  | some i =>
    let power1 ← extension.Fq16.mul power gamma
    let i1 ← lo + i
    let i2 := Slice.len values
    if i1 < i2
    then
      let i3 ← lo + i
      let i4 ← Slice.index_usize values i3
      let f ← extension.Fq16.scale power1 i4
      let sum1 ← extension.Fq16.add sum f
      ok (cont (iter1, power1, sum1))
    else ok (cont (iter1, power1, sum))

/-- [nunatak_stateless::engine::weighted]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.weighted_loop
  (iter : core.ops.range.Range Std.Usize) (gamma : extension.Fq16)
  (values : Slice Std.U32) (lo : Std.Usize) (power : extension.Fq16)
  (sum : extension.Fq16) :
  Result (extension.Fq16 × extension.Fq16)
  := do
  loop
    (fun (iter1, power1, sum1) => engine.weighted_loop.body gamma values lo
      iter1 power1 sum1)
    (iter, power, sum)

/-- [nunatak_stateless::engine::weighted]:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.weighted
  (gamma : extension.Fq16) (before : extension.Fq16) (values : Slice Std.U32)
  (lo : Std.Usize) (count : Std.Usize) :
  Result (extension.Fq16 × extension.Fq16)
  := do
  engine.weighted_loop { start := 0#usize, «end» := count } gamma values lo
    before extension.Fq16.ZERO

/-- [nunatak_stateless::engine::nu_of]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.nu_of_loop.body
  (prover : Std.Usize) (gamma : extension.Fq16) (windows : Slice engine.Window)
  (sent : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (nu : extension.Fq16)
  (power : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    extension.Fq16) extension.Fq16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nu)
  | some k =>
    let w ← Slice.index_usize windows k
    let count ← lift (core.num.Usize.saturating_sub w.hi w.lo)
    let b ← engine.Window.has w prover
    if b
    then
      let i := Slice.len sent
      if k < i
      then
        let v ← Slice.index_usize sent k
        let s := alloc.vec.Vec.deref v
        let (sum, after) ← engine.weighted gamma power s 0#usize count
        let s1 ← lift (Array.to_slice w.parties)
        let i1 ← engine.lagrange s1 prover 0#u32
        let f ← extension.Fq16.scale sum i1
        let nu1 ← extension.Fq16.add nu f
        ok (cont (iter1, nu1, after))
      else
        let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let (_, power1) ← engine.weighted gamma power s 0#usize count
        ok (cont (iter1, nu, power1))
    else
      let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
      let (_, power1) ← engine.weighted gamma power s 0#usize count
      ok (cont (iter1, nu, power1))

/-- [nunatak_stateless::engine::nu_of]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.nu_of_loop
  (iter : core.ops.range.Range Std.Usize) (prover : Std.Usize)
  (gamma : extension.Fq16) (windows : Slice engine.Window)
  (sent : Slice (alloc.vec.Vec Std.U32)) (nu : extension.Fq16)
  (power : extension.Fq16) :
  Result extension.Fq16
  := do
  loop
    (fun (iter1, nu1, power1) => engine.nu_of_loop.body prover gamma windows
      sent iter1 nu1 power1)
    (iter, nu, power)

/-- [nunatak_stateless::engine::nu_of]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.nu_of
  (prover : Std.Usize) (gamma : extension.Fq16) (windows : Slice engine.Window)
  (sent : Slice (alloc.vec.Vec Std.U32)) :
  Result extension.Fq16
  := do
  let i := Slice.len windows
  engine.nu_of_loop { start := 0#usize, «end» := i } prover gamma windows sent
    extension.Fq16.ZERO extension.Fq16.ONE

/-- [nunatak_stateless::engine::proof_digest]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.proof_digest
  (ctx : Array Std.U8 64#usize) (prover : Std.Usize) (proof : engine.Proof) :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice ctx)
  let c1 ← bytes.Code.fixed c s
  let i ← lift (UScalar.cast .U32 prover)
  let code1 ← bytes.Code.number c1 i
  let v ← engine.Proof.put proof code1.bytes
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8 ]))
  let s2 := alloc.vec.Vec.deref v
  oracle.view s1 s2

/-- [nunatak_stateless::engine::digest]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.digest_loop.body
  (provers : Slice Std.Usize) (proofs : Slice engine.Proof)
  (iter : core.ops.range.Range Std.Usize) (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some k =>
    let p ← Slice.index_usize proofs k
    let bytes1 ← engine.Proof.put p (alloc.vec.Vec.new Std.U8)
    let i ← Slice.index_usize provers k
    let i1 ← lift (UScalar.cast .U32 i)
    let c ← bytes.Code.number code1 i1
    let s := alloc.vec.Vec.deref bytes1
    let code2 ← bytes.Code.string c s
    ok (cont (iter1, code2))

/-- [nunatak_stateless::engine::digest]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.digest_loop
  (iter : core.ops.range.Range Std.Usize) (provers : Slice Std.Usize)
  (proofs : Slice engine.Proof) (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => engine.digest_loop.body provers proofs iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::engine::digest]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.digest
  (ctx : Array Std.U8 64#usize) (provers : Slice Std.Usize)
  (proofs : Slice engine.Proof) :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice ctx)
  let code1 ← bytes.Code.fixed c s
  let i := Slice.len provers
  let code2 ←
    engine.digest_loop { start := 0#usize, «end» := i } provers proofs code1
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8, 115#u8 ]))
  let s2 := alloc.vec.Vec.deref code2.bytes
  oracle.view s1 s2

/-- [nunatak_stateless::engine::bare_ends]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.bare_ends_loop.body
  (mask : Slice extension.Fq16) (v : alloc.vec.Vec extension.Fq16)
  (r : Slice extension.Fq16) (iter : core.ops.range.Range Std.Usize)
  (claims : engine.Claims) (sum : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Claims ×
    extension.Fq16) (engine.Claims × extension.Fq16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claims, sum))
  | some k =>
    let i ← 2#usize * k
    let f ← Slice.index_usize mask i
    let i1 ← 2#usize * k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i1
    let at0 ← extension.Fq16.add f f1
    let i2 ← 2#usize * k
    let i3 ← i2 + 1#usize
    let f2 ← Slice.index_usize mask i3
    let i4 ← 2#usize * k
    let i5 ← i4 + 1#usize
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) v i5
    let at2 ← extension.Fq16.add f2 f3
    let f4 ← extension.Fq16.sub sum at0
    let f5 ← Slice.index_usize r k
    let sum1 ← engine.quad at0 f4 at2 f5
    let f6 ← Slice.index_usize r k
    let claims1 ← engine.Claims.fold claims f6
    ok (cont (iter1, claims1, sum1))

/-- [nunatak_stateless::engine::bare_ends]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.bare_ends_loop
  (iter : core.ops.range.Range Std.Usize) (claims : engine.Claims)
  (mask : Slice extension.Fq16) (v : alloc.vec.Vec extension.Fq16)
  (r : Slice extension.Fq16) (sum : extension.Fq16) :
  Result (engine.Claims × extension.Fq16)
  := do
  loop
    (fun (iter1, claims1, sum1) => engine.bare_ends_loop.body mask v r iter1
      claims1 sum1)
    (iter, claims, sum)

/-- [nunatak_stateless::engine::bare_ends]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.bare_ends
  (claims : engine.Claims) (mask : Slice extension.Fq16) (proof : engine.Proof)
  (r : Slice extension.Fq16) :
  Result (core.result.Result (Array extension.Fq16 3#usize) Abort)
  := do
  let i := Slice.len r
  let c ← i - 1#usize
  let f ← Slice.index_usize r c
  let b ← extension.Fq16.Insts.CoreCmpPartialEqFq16.eq f extension.Fq16.ONE
  if b
  then ok (core.result.Result.Err Abort.Proof)
  else
    let sum ← extension.Fq16.sub proof.nu claims.linear
    let (claims1, sum1) ←
      engine.bare_ends_loop { start := 0#usize, «end» := c } claims mask
        proof.rounds r sum
    let i1 ← 2#usize * c
    let f1 ← Slice.index_usize mask i1
    let i2 ← 2#usize * c
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) proof.rounds i2
    let at0 ← extension.Fq16.add f1 f2
    let i3 ← 2#usize * c
    let i4 ← i3 + 1#usize
    let f3 ← Slice.index_usize mask i4
    let i5 ← 2#usize * c
    let i6 ← i5 + 1#usize
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) proof.rounds i6
    let at2 ← extension.Fq16.add f3 f4
    let i7 ← 2#usize * c
    let i8 ← i7 + 2#usize
    let f5 ← Slice.index_usize mask i8
    let f6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) claims1.x 0#usize
    let f7 ← Slice.index_usize r c
    let f8 ← engine.line f5 f6 f7
    let i9 ← 2#usize * c
    let i10 ← i9 + 3#usize
    let f9 ← Slice.index_usize mask i10
    let f10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) claims1.y 0#usize
    let f11 ← Slice.index_usize r c
    let g ← engine.line f9 f10 f11
    let f12 ← Slice.index_usize r c
    let f13 ← engine.quad at0 sum1 at2 f12
    ok (core.result.Result.Ok (Array.make 3#usize [ f8, g, f13 ]))

/-- [nunatak_stateless::engine::ends]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.ends_loop.body
  (hide : alloc.vec.Vec extension.Fq16) (iter : core.ops.range.Range Std.Usize)
  (out : Array extension.Fq16 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array extension.Fq16
    3#usize)) (Array extension.Fq16 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let f ← Array.index_usize out e
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        extension.Fq16) hide e
    let f2 ← extension.Fq16.add f f1
    let f3 ← ct.open extension.Fq16.Insts.CoreMarkerCopy f2
    let a ← Array.update out e f3
    ok (cont (iter1, a))

/-- [nunatak_stateless::engine::ends]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.ends_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array extension.Fq16 3#usize)
  (hide : alloc.vec.Vec extension.Fq16) :
  Result (Array extension.Fq16 3#usize)
  := do
  loop
    (fun (iter1, out1) => engine.ends_loop.body hide iter1 out1)
    (iter, out)

/-- [nunatak_stateless::engine::ends]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.ends
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (prover : Std.Usize) (ctx : Array Std.U8 64#usize) (gamma : extension.Fq16)
  (windows : Slice engine.Window) (products : Slice engine.Product)
  (proof : engine.Proof) :
  Result (core.result.Result (Array extension.Fq16 3#usize) Abort)
  := do
  let v ← engine.sizes_of products
  let s := alloc.vec.Vec.deref v
  let b ← engine.covers windows s
  if b
  then
    let i ← engine.claims_of windows prover
    if i = 0#usize
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let c ← engine.levels windows prover
      let i1 := alloc.vec.Vec.len proof.rounds
      let i2 ← 2#usize * c
      let i3 ← i2 + 2#usize
      if i1 != i3
      then ok (core.result.Result.Err Abort.Proof)
      else
        let mask ← engine.masks seeds me prover ctx c
        let claims ← engine.Claims.gather prover gamma windows products
        let s1 := alloc.vec.Vec.deref mask
        let v1 ← engine.challenges ctx prover proof
        let s2 := alloc.vec.Vec.deref v1
        let bare ← engine.bare_ends claims s1 proof s2
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            extension.Fq16.Insts.ZeroizeDefaultIsZeroes) mask
        let cf ← core.result.Result.Insts.CoreOpsTry.branch bare
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s3 ←
            lift (Array.to_slice
              (Array.make 6#usize [
                118#u8, 97#u8, 110#u8, 105#u8, 115#u8, 104#u8
                ]))
          let a ← engine.proof_digest ctx prover proof
          let i4 ← lift (UScalar.cast .U32 prover)
          let «name» ← engine.label s3 a i4
          let s4 := alloc.vec.Vec.deref «name»
          let i5 ← engine.END_VALUES
          let v2 ← engine.vanishing_share seeds me prover s4 i5
          let hide ← engine.elements v2
          let out ←
            engine.ends_loop { start := 0#usize, «end» := 3#usize } val hide
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              extension.Fq16.Insts.ZeroizeDefaultIsZeroes) hide
          ok (core.result.Result.Ok out)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array extension.Fq16 3#usize) (core.convert.FromSame Abort)
            residual
  else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak_stateless::engine::on_line]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.on_line
  (a : Std.Usize) (va : Slice Std.U32) (b : Std.Usize) (vb : Slice Std.U32)
  (i : Std.Usize) (vi : Slice Std.U32) :
  Result Bool
  := do
  let i1 := Slice.len va
  let i2 := Slice.len vb
  if i1 = i2
  then
    let i3 := Slice.len va
    let i4 := Slice.len vi
    if i3 = i4
    then
      let s ← lift (Array.to_slice (Array.make 2#usize [ a, b ]))
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ va, vb ]))
      let i5 ← engine.point i
      let v ← engine.interpolate s s1 i5
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
          v ()
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 s2 vi
    else ok false
  else ok false

/-- [nunatak_stateless::engine::met]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.met_loop.body
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) (a : Std.Usize)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (on : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 4#usize))
    (Array Bool 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done on)
  | some i =>
    let o1 ← Array.index_usize vectors a
    let o2 ← Array.index_usize vectors b
    let o3 ← Array.index_usize vectors i
    let (iter2, b1) ←
      match o1 with
      | none => ok (iter1, false)
      | some va =>
        match o2 with
        | none => ok (iter1, false)
        | some vb =>
          do
          let b2 : Bool ←
            match o3 with
            | none => ok false
            | some vi =>
              let s := alloc.vec.Vec.deref va
              let s1 := alloc.vec.Vec.deref vb
              let s2 := alloc.vec.Vec.deref vi
              engine.on_line a s b s1 i s2
          ok (iter1, b2)
    let a1 ← Array.update on i b1
    ok (cont (iter2, a1))

/-- [nunatak_stateless::engine::met]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.met_loop
  (iter : core.ops.range.Range Std.Usize)
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) (a : Std.Usize)
  (b : Std.Usize) (on : Array Bool 4#usize) :
  Result (Array Bool 4#usize)
  := do
  loop
    (fun (iter1, on1) => engine.met_loop.body vectors a b iter1 on1)
    (iter, on)

/-- [nunatak_stateless::engine::met]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.met
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) (a : Std.Usize)
  (b : Std.Usize) :
  Result (Array Bool 4#usize)
  := do
  let on := Array.repeat 4#usize false
  engine.met_loop { start := 0#usize, «end» := params.PARTIES } vectors a b on

/-- [nunatak_stateless::engine::fit]: loop body 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.fit_loop0_loop0.body
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (found : Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option ((Array
    Std.Usize 2#usize) × (Array Bool 4#usize)))) (Option ((Array Std.Usize
    2#usize) × (Array Bool 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some b =>
    let b1 := core.option.Option.is_none found
    if b1
    then
      let on ← engine.met vectors a b
      let b2 ← Array.index_usize on 0#usize
      let i ← lift (UScalar.cast_fromBool .Usize b2)
      let b3 ← Array.index_usize on 1#usize
      let i1 ← lift (UScalar.cast_fromBool .Usize b3)
      let i2 ← i + i1
      let b4 ← Array.index_usize on 2#usize
      let i3 ← lift (UScalar.cast_fromBool .Usize b4)
      let i4 ← i2 + i3
      let b5 ← Array.index_usize on 3#usize
      let i5 ← lift (UScalar.cast_fromBool .Usize b5)
      let i6 ← i4 + i5
      if i6 >= 3#usize
      then ok (cont (iter1, some (Array.make 2#usize [ a, b ], on)))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::engine::fit]: loop 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.fit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  (found : Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize)))
  (a : Std.Usize) :
  Result (Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize)))
  := do
  loop
    (fun (iter1, found1) => engine.fit_loop0_loop0.body vectors a iter1 found1)
    (iter, found)

/-- [nunatak_stateless::engine::fit]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.fit_loop0.body
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (found : Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option ((Array
    Std.Usize 2#usize) × (Array Bool 4#usize)))) (Option ((Array Std.Usize
    2#usize) × (Array Bool 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let i ← a + 1#usize
    let found1 ←
      engine.fit_loop0_loop0 { start := i, «end» := params.PARTIES } vectors
        found a
    ok (cont (iter1, found1))

/-- [nunatak_stateless::engine::fit]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.fit_loop0
  (iter : core.ops.range.Range Std.Usize)
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  (found : Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize))) :
  Result (Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize)))
  := do
  loop
    (fun (iter1, found1) => engine.fit_loop0.body vectors iter1 found1)
    (iter, found)

/-- [nunatak_stateless::engine::fit]:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[reducible]
def _root_.nunatak_stateless.engine.fit
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) :
  Result (Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize)))
  := do
  engine.fit_loop0 { start := 0#usize, «end» := params.PARTIES } vectors none

/-- [nunatak_stateless::engine::meets]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.meets
  (pair : Array Std.Usize 2#usize) (va : Slice Std.U32) (vb : Slice Std.U32)
  (k : Std.Usize) (prover : Std.Usize) :
  Result Bool
  := do
  let i ← engine.END_VALUES
  let lo ← i * k
  let i1 ← engine.END_VALUES
  let i2 ← i1 * k
  let i3 ← engine.END_VALUES
  let hi ← i2 + i3
  let s ← lift (Array.to_slice pair)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) va { start := lo, «end» := hi }
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) vb { start := lo, «end» := hi }
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let i4 ← engine.point prover
  let v ← engine.interpolate s s3 i4
  let e ← engine.elements v
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      e 0#usize
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      e 1#usize
  let f2 ← extension.Fq16.mul f f1
  let f3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice extension.Fq16)
      e 2#usize
  extension.Fq16.Insts.CoreCmpPartialEqFq16.eq f2 f3

/-- [nunatak_stateless::engine::failed_on]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.failed_on_loop.body
  (provers : Slice Std.Usize) (pair : Array Std.Usize 2#usize)
  (va : Slice Std.U32) (vb : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize provers k
    let b ← engine.meets pair va vb k i
    if b
    then ok (cont (iter1, out))
    else
      let i1 ← Slice.index_usize provers k
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))

/-- [nunatak_stateless::engine::failed_on]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.failed_on_loop
  (iter : core.ops.range.Range Std.Usize) (provers : Slice Std.Usize)
  (pair : Array Std.Usize 2#usize) (va : Slice Std.U32) (vb : Slice Std.U32)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => engine.failed_on_loop.body provers pair va vb iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::engine::failed_on]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.failed_on
  (provers : Slice Std.Usize) (pair : Array Std.Usize 2#usize)
  (va : Slice Std.U32) (vb : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len provers
  if i > params.PARTIES
  then ok none
  else
    let i1 := Slice.len va
    let i2 := Slice.len provers
    let i3 ← engine.END_VALUES
    let i4 ← i3 * i2
    if i1 != i4
    then ok none
    else
      let i5 := Slice.len vb
      let i6 := Slice.len va
      if i5 != i6
      then ok none
      else
        let i7 := Slice.len provers
        let out ←
          engine.failed_on_loop { start := 0#usize, «end» := i7 } provers pair
            va vb (alloc.vec.Vec.new Std.Usize)
        ok (some out)

/-- [nunatak_stateless::engine::failed]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.failed
  (provers : Slice Std.Usize)
  (ends : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let o ← engine.fit ends
  match o with
  | none => ok none
  | some p =>
    let (pair, _) := p
    let i ← Array.index_usize pair 0#usize
    let o1 ← Array.index_usize ends i
    let i1 ← Array.index_usize pair 1#usize
    let o2 ← Array.index_usize ends i1
    match o1 with
    | none => ok none
    | some va =>
      match o2 with
      | none => ok none
      | some vb =>
        let s := alloc.vec.Vec.deref va
        let s1 := alloc.vec.Vec.deref vb
        engine.failed_on provers pair s s1

/-- [nunatak_stateless::engine::all_provers]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.all_provers_loop.body
  (windows : Slice engine.Window) (iter : core.ops.range.Range Std.Usize)
  (expected : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expected)
  | some party1 =>
    let i ← engine.claims_of windows party1
    if i > 0#usize
    then
      let expected1 ← alloc.vec.Vec.push expected party1
      ok (cont (iter1, expected1))
    else ok (cont (iter1, expected))

/-- [nunatak_stateless::engine::all_provers]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.all_provers_loop
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (expected : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, expected1) => engine.all_provers_loop.body windows iter1
      expected1)
    (iter, expected)

/-- [nunatak_stateless::engine::all_provers]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.all_provers
  (provers : Slice Std.Usize) (windows : Slice engine.Window) :
  Result Bool
  := do
  let expected ←
    engine.all_provers_loop { start := 0#usize, «end» := params.PARTIES }
      windows (alloc.vec.Vec.new Std.Usize)
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.Usize)
      expected ()
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize provers s

/-- [nunatak_stateless::engine::sums_meet]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.sums_meet_loop0.body
  (proofs : Slice engine.Proof) (iter : core.ops.range.Range Std.Usize)
  (claimed : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16)
    extension.Fq16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done claimed)
  | some k =>
    let p ← Slice.index_usize proofs k
    let claimed1 ← extension.Fq16.add claimed p.nu
    ok (cont (iter1, claimed1))

/-- [nunatak_stateless::engine::sums_meet]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.sums_meet_loop0
  (iter : core.ops.range.Range Std.Usize) (proofs : Slice engine.Proof)
  (claimed : extension.Fq16) :
  Result extension.Fq16
  := do
  loop
    (fun (iter1, claimed1) => engine.sums_meet_loop0.body proofs iter1
      claimed1)
    (iter, claimed)

/-- [nunatak_stateless::engine::sums_meet]: loop body 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.sums_meet_loop1.body
  (gamma : extension.Fq16) (windows : Slice engine.Window)
  (opened : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (power : extension.Fq16)
  (shown : extension.Fq16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    extension.Fq16) extension.Fq16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shown)
  | some k =>
    let w ← Slice.index_usize windows k
    let v ← Slice.index_usize opened w.segment
    let s := alloc.vec.Vec.deref v
    let i ← w.hi - w.lo
    let (sum, after) ← engine.weighted gamma power s w.lo i
    let shown1 ← extension.Fq16.add shown sum
    ok (cont (iter1, after, shown1))

/-- [nunatak_stateless::engine::sums_meet]: loop 1:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.sums_meet_loop1
  (iter : core.ops.range.Range Std.Usize) (gamma : extension.Fq16)
  (windows : Slice engine.Window) (opened : Slice (alloc.vec.Vec Std.U32))
  (power : extension.Fq16) (shown : extension.Fq16) :
  Result extension.Fq16
  := do
  loop
    (fun (iter1, power1, shown1) => engine.sums_meet_loop1.body gamma windows
      opened iter1 power1 shown1)
    (iter, power, shown)

/-- [nunatak_stateless::engine::sums_meet]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.sums_meet
  (proofs : Slice engine.Proof) (gamma : extension.Fq16)
  (windows : Slice engine.Window) (opened : Slice (alloc.vec.Vec Std.U32)) :
  Result Bool
  := do
  let i := Slice.len proofs
  let claimed ←
    engine.sums_meet_loop0 { start := 0#usize, «end» := i } proofs
      extension.Fq16.ZERO
  let i1 := Slice.len windows
  let shown ←
    engine.sums_meet_loop1 { start := 0#usize, «end» := i1 } gamma windows
      opened extension.Fq16.ONE extension.Fq16.ZERO
  extension.Fq16.Insts.CoreCmpPartialEqFq16.eq claimed shown

/-- [nunatak_stateless::engine::check]: loop body 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.engine.check_loop.body
  (opened : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (sizes : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sizes)
  | some s =>
    let v ← Slice.index_usize opened s
    let i := alloc.vec.Vec.len v
    let sizes1 ← alloc.vec.Vec.push sizes i
    ok (cont (iter1, sizes1))

/-- [nunatak_stateless::engine::check]: loop 0:
    Source: 'nunatak-stateless/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.engine.check_loop
  (iter : core.ops.range.Range Std.Usize)
  (opened : Slice (alloc.vec.Vec Std.U32)) (sizes : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, sizes1) => engine.check_loop.body opened iter1 sizes1)
    (iter, sizes)

/-- [nunatak_stateless::engine::check]:
    Source: 'nunatak-stateless/src/engine.rs' -/
def _root_.nunatak_stateless.engine.check
  (me : Std.Usize) (provers : Slice Std.Usize) (proofs : Slice engine.Proof)
  (ends : Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  (gamma : extension.Fq16) (windows : Slice engine.Window)
  (opened : Slice (alloc.vec.Vec Std.U32)) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len opened
  let sizes := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len opened
  let sizes1 ← engine.check_loop { start := 0#usize, «end» := i1 } opened sizes
  let s := alloc.vec.Vec.deref sizes1
  let b ← engine.covers windows s
  if b
  then
    let b1 ← engine.all_provers provers windows
    if b1
    then
      let i2 := Slice.len proofs
      let i3 := Slice.len provers
      if i2 != i3
      then ok (core.result.Result.Err Abort.Proof)
      else
        let o ← engine.fit ends
        let own : Bool ←
          match o with
          | none => ok false
          | some p =>
            let (_, on) := p
            if me < params.PARTIES
            then Array.index_usize on me
            else ok false
        let o1 ← engine.failed provers ends
        let proved : Bool ←
          match o1 with
          | none => ok false
          | some list => alloc.vec.Vec.is_empty Global list
        if own
        then
          if proved
          then
            let b2 ← engine.sums_meet proofs gamma windows opened
            if b2
            then ok (core.result.Result.Ok ())
            else ok (core.result.Result.Err Abort.Proof)
          else ok (core.result.Result.Err Abort.Proof)
        else ok (core.result.Result.Err Abort.Proof)
    else ok (core.result.Result.Err Abort.Proof)
  else ok (core.result.Result.Err Abort.Proof)

end nunatak_stateless
