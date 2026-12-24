-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Keycircuit
import Rust.GyreHelpedBatch.Funs.Shows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::image::flat]: loop body 0:
    Source: 'gyre-helped/src/image.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.image.flat_loop.body
  (list : Slice (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some p =>
    let e ← Slice.index_usize list p
    let values1 ← extension.Ext.push_to e values
    ok (cont (iter1, values1))

/-- [gyre_helped::image::flat]: loop 0:
    Source: 'gyre-helped/src/image.rs' -/
@[rust_loop]
def _root_.gyre_helped.image.flat_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (extension.Ext 11#usize)) (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => image.flat_loop.body list iter1 values1)
    (iter, values)

/-- [gyre_helped::image::flat]:
    Source: 'gyre-helped/src/image.rs' -/
def _root_.gyre_helped.image.flat
  (list : Slice (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len list
  let i1 ← 11#usize * i
  let values := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 := Slice.len list
  image.flat_loop { start := 0#usize, «end» := i2 } list values

/-- [gyre_helped::image::image]: loop body 0:
    Source: 'gyre-helped/src/image.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.image.image_loop.body
  (k : alloc.vec.Vec (extension.Ext 11#usize))
  (base : alloc.vec.Vec (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some p =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) k p
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) base p
    let e2 ← extension.Ext.times e e1
    let products1 ← alloc.vec.Vec.push products e2
    ok (cont (iter1, products1))

/-- [gyre_helped::image::image]: loop 0:
    Source: 'gyre-helped/src/image.rs' -/
@[rust_loop]
def _root_.gyre_helped.image.image_loop
  (iter : core.ops.range.Range Std.Usize)
  (k : alloc.vec.Vec (extension.Ext 11#usize))
  (base : alloc.vec.Vec (extension.Ext 11#usize))
  (products : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, products1) => image.image_loop.body k base iter1 products1)
    (iter, products)

/-- [gyre_helped::image::image]:
    Source: 'gyre-helped/src/image.rs' -/
def _root_.gyre_helped.image.image («public» : key.Public) : Result (alloc.vec.Vec Std.U8) := do
  let u ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      «public».t { «end» := key.N1 }
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      «public».t { «end» := key.E_VALUES }
  let v ← shows.apply «public».stock.a u
  let s1 := alloc.vec.Vec.deref v
  let all ← key.vector s u s1
  let s2 := alloc.vec.Vec.deref all
  let v1 ← image.flat s2
  let s3 := alloc.vec.Vec.deref v1
  let k ← keycircuit.slots_of s3
  let base ← key.sigma «public» u
  let products :=
    alloc.vec.Vec.with_capacity (extension.Ext 11#usize) 256#usize
  let products1 ←
    image.image_loop { start := 0#usize, «end» := 256#usize } k base products
  let s4 := alloc.vec.Vec.deref all
  let s5 := alloc.vec.Vec.deref all
  let tag ← key.inner s4 s5
  let s6 := alloc.vec.Vec.deref products1
  let all1 ←
    alloc.vec.Vec.extend_from_slice (extension.Ext.Insts.CoreCloneClone
      11#usize) all s6
  let all2 ← alloc.vec.Vec.push all1 tag
  let s7 := alloc.vec.Vec.deref products1
  let a ← Array.index_usize «public».t_hat 0#usize
  let e ← key.against s7 a
  let all3 ← alloc.vec.Vec.push all2 e
  let s8 := alloc.vec.Vec.deref all3
  let v2 ← image.flat s8
  let s9 := alloc.vec.Vec.deref v2
  hash.bytes_of s9

end gyre_helped
