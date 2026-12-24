-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Hash
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::tree::depth]: loop body 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop_body]
def _root_.pingo.tree.depth_loop.body
  (n : Std.Usize) (d : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← 1#usize <<< d
  if i < n
  then let d1 ← d + 1#usize
       ok (cont d1)
  else ok (done d)

/-- [pingo::tree::depth]: loop 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop]
def _root_.pingo.tree.depth_loop (n : Std.Usize) (d : Std.Usize) : Result Std.Usize := do
  loop
    (fun d1 => tree.depth_loop.body n d1)
    d

/-- [pingo::tree::depth]:
    Source: 'glaze/shared/src/tree.rs' -/
@[reducible]
def _root_.pingo.tree.depth (n : Std.Usize) : Result Std.Usize := do
  tree.depth_loop n 0#usize

/-- [pingo::tree::node]:
    Source: 'glaze/shared/src/tree.rs' -/
def _root_.pingo.tree.node
  («name» : Slice Std.U8) (place : Std.Usize) (left : Array Std.U8 64#usize)
  (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U32 place)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice left)
  let s2 ← lift (Array.to_slice right)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ «name», s, s1, s2 ]))
  hash.digest (Rust.toStr "pingo/node") s3

/-- [pingo::tree::build]: loop body 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop_body]
def _root_.pingo.tree.build_loop.body
  («name» : Slice Std.U8)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec (Array Std.U8 64#usize))) (alloc.vec.Vec
    (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← 2#usize * p
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) out i
    let i1 ← 2#usize * p
    let i2 ← i1 + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) out i2
    let a2 ← tree.node «name» p a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out p
    let out1 := index_mut_back a2
    ok (cont (iter1, out1))

/-- [pingo::tree::build]: loop 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop]
def _root_.pingo.tree.build_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  («name» : Slice Std.U8) (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => tree.build_loop.body «name» iter1 out1)
    (iter, out)

/-- [pingo::tree::build]:
    Source: 'glaze/shared/src/tree.rs' -/
def _root_.pingo.tree.build
  («name» : Slice Std.U8) (leaves : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len leaves
  let i1 ← tree.depth i
  let width ← 1#usize <<< i1
  let a := Array.repeat 64#usize 0#u8
  let i2 ← 2#usize * width
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      i2
  let i3 := Slice.len leaves
  let i4 ← width + i3
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.U8 64#usize)) out { start := width, «end» := i4 }
  let s1 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 64#usize
      core.marker.CopyU8) s leaves
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 1#usize, «end» := width }
  let out1 := index_mut_back s1
  tree.build_loop iter «name» out1

/-- [pingo::tree::path]: loop body 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop_body]
def _root_.pingo.tree.path_loop.body
  (nodes : Slice (Array Std.U8 64#usize))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize)
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  if «at» > 1#usize
  then
    let i ← lift («at» ^^^ 1#usize)
    let a ← Slice.index_usize nodes i
    let out1 ← alloc.vec.Vec.push out a
    let at1 ← «at» / 2#usize
    ok (cont (out1, at1))
  else ok (done out)

/-- [pingo::tree::path]: loop 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop]
def _root_.pingo.tree.path_loop
  (nodes : Slice (Array Std.U8 64#usize))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (out1, at1) => tree.path_loop.body nodes out1 at1)
    (out, «at»)

/-- [pingo::tree::path]:
    Source: 'glaze/shared/src/tree.rs' -/
def _root_.pingo.tree.path
  (nodes : Slice (Array Std.U8 64#usize)) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len nodes
  let i1 ← i / 2#usize
  let «at» ← i1 + k
  tree.path_loop nodes (alloc.vec.Vec.new (Array Std.U8 64#usize)) «at»

/-- [pingo::tree::root]: loop body 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop_body]
def _root_.pingo.tree.root_loop.body
  («name» : Slice Std.U8) (path : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (h : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Array
    Std.U8 64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some i =>
    let b ← core.num.Usize.is_multiple_of «at» 2#usize
    let h1 ←
      if b
      then
        do
        let i1 ← «at» / 2#usize
        let a ← Slice.index_usize path i
        tree.node «name» i1 h a
      else
        do
        let i1 ← «at» / 2#usize
        let a ← Slice.index_usize path i
        tree.node «name» i1 a h
    let at1 ← «at» / 2#usize
    ok (cont (iter1, at1, h1))

/-- [pingo::tree::root]: loop 0:
    Source: 'glaze/shared/src/tree.rs' -/
@[rust_loop]
def _root_.pingo.tree.root_loop
  (iter : core.ops.range.Range Std.Usize) («name» : Slice Std.U8)
  (path : Slice (Array Std.U8 64#usize)) («at» : Std.Usize)
  (h : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, at1, h1) => tree.root_loop.body «name» path iter1 at1 h1)
    (iter, «at», h)

/-- [pingo::tree::root]:
    Source: 'glaze/shared/src/tree.rs' -/
def _root_.pingo.tree.root
  («name» : Slice Std.U8) (leaf : Array Std.U8 64#usize) (k : Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len path
  let i1 ← 1#usize <<< i
  let «at» ← i1 + k
  let i2 := Slice.len path
  tree.root_loop { start := 0#usize, «end» := i2 } «name» path «at» leaf

end pingo
