-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::tree::{glaze::tree::Tree}::root]:
    Source: 'glaze/core/src/tree.rs' -/
def _root_.glaze.tree.Tree.root (self : tree.Tree) : Result (Array Std.U8 64#usize) := do
  let i := alloc.vec.Vec.len self.levels
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.U8 64#usize))) self.levels i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
    64#usize)) v 0#usize

/-- [glaze::tree::node]:
    Source: 'glaze/core/src/tree.rs' -/
def _root_.glaze.tree.node
  (a : Array Std.U8 64#usize) (b : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 116#u8, 114#u8, 101#u8,
        101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice b)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  mldsa.keccak.Xof.digest64 x2

/-- [glaze::tree::{glaze::tree::Tree}::new]: loop body 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze.tree.Tree.new_loop0.body
  (leaves : Slice (Array Std.U8 64#usize)) (width : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len leaves
  if width < i
  then let width1 ← width * 2#usize
       ok (cont width1)
  else ok (done width)

/-- [glaze::tree::{glaze::tree::Tree}::new]: loop 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop]
def _root_.glaze.tree.Tree.new_loop0
  (leaves : Slice (Array Std.U8 64#usize)) (width : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun width1 => tree.Tree.new_loop0.body leaves width1)
    width

/-- [glaze::tree::{glaze::tree::Tree}::new]: loop body 2:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze.tree.Tree.new_loop1_loop0.body
  (last : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some i =>
    let i1 ← 2#usize * i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) last i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) last i3
    let a2 ← tree.node a a1
    let next1 ← alloc.vec.Vec.push next a2
    ok (cont (iter1, next1))

/-- [glaze::tree::{glaze::tree::Tree}::new]: loop 2:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop]
def _root_.glaze.tree.Tree.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (last : alloc.vec.Vec (Array Std.U8 64#usize))
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, next1) => tree.Tree.new_loop1_loop0.body last iter1 next1)
    (iter, next)

/-- [glaze::tree::{glaze::tree::Tree}::new]: loop body 1:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze.tree.Tree.new_loop1.body
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let i := alloc.vec.Vec.len levels
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.U8 64#usize))) levels i1
  let i2 := alloc.vec.Vec.len v
  if i2 > 1#usize
  then
    let i3 := alloc.vec.Vec.len levels
    let i4 ← i3 - 1#usize
    let last ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 64#usize))) levels i4
    let i5 := alloc.vec.Vec.len last
    let i6 ← i5 / 2#usize
    let next := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i6
    let i7 := alloc.vec.Vec.len last
    let i8 ← i7 / 2#usize
    let next1 ←
      tree.Tree.new_loop1_loop0 { start := 0#usize, «end» := i8 } last next
    let levels1 ← alloc.vec.Vec.push levels next1
    ok (cont levels1)
  else ok (done levels)

/-- [glaze::tree::{glaze::tree::Tree}::new]: loop 1:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop]
def _root_.glaze.tree.Tree.new_loop1
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun levels1 => tree.Tree.new_loop1.body levels1)
    levels

/-- [glaze::tree::{glaze::tree::Tree}::new]:
    Source: 'glaze/core/src/tree.rs' -/
def _root_.glaze.tree.Tree.new
  (leaves : Slice (Array Std.U8 64#usize)) : Result tree.Tree := do
  let width ← tree.Tree.new_loop0 leaves 1#usize
  let level ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
      core.clone.CloneU8) leaves
  let a := Array.repeat 64#usize 0#u8
  let level1 ←
    alloc.vec.Vec.resize (core.clone.CloneArray 64#usize core.clone.CloneU8)
      level width a
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ level1 ] : Array
      (alloc.vec.Vec (Array Std.U8 64#usize)) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let levels ← tree.Tree.new_loop1 ret
  ok { levels }

/-- [glaze::tree::{glaze::tree::Tree}::path]: loop body 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze.tree.Tree.path_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 64#usize))) v l
    let i ← lift («at» ^^^ 1#usize)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v1 i
    let out1 ← alloc.vec.Vec.push out a
    let at1 ← «at» / 2#usize
    ok (cont (iter1, out1, at1))

/-- [glaze::tree::{glaze::tree::Tree}::path]: loop 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop]
def _root_.glaze.tree.Tree.path_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1, at1) => tree.Tree.path_loop.body v iter1 out1 at1)
    (iter, out, «at»)

/-- [glaze::tree::{glaze::tree::Tree}::path]:
    Source: 'glaze/core/src/tree.rs' -/
def _root_.glaze.tree.Tree.path
  (self : tree.Tree) (i : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i1 := alloc.vec.Vec.len self.levels
  let i2 ← i1 - 1#usize
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i2
  let i3 := alloc.vec.Vec.len self.levels
  let i4 ← i3 - 1#usize
  tree.Tree.path_loop { start := 0#usize, «end» := i4 } self.levels out i

/-- [glaze::tree::depth]: loop body 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze.tree.depth_loop.body
  (n : Std.Usize) (d : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← 1#usize <<< d
  if i < n
  then let d1 ← d + 1#usize
       ok (cont d1)
  else ok (done d)

/-- [glaze::tree::depth]: loop 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop]
def _root_.glaze.tree.depth_loop (n : Std.Usize) (d : Std.Usize) : Result Std.Usize := do
  loop
    (fun d1 => tree.depth_loop.body n d1)
    d

/-- [glaze::tree::depth]:
    Source: 'glaze/core/src/tree.rs' -/
@[reducible]
def _root_.glaze.tree.depth (n : Std.Usize) : Result Std.Usize := do
  tree.depth_loop n 0#usize

/-- [glaze::tree::check]: loop body 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze.tree.check_loop.body
  (iter : core.slice.iter.Iter (Array Std.U8 64#usize)) («at» : Std.Usize)
  (h : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.slice.iter.Iter (Array Std.U8 64#usize)) ×
    Std.Usize × (Array Std.U8 64#usize)) (Std.Usize × (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done («at», h))
  | some s =>
    let b ← core.num.Usize.is_multiple_of «at» 2#usize
    let h1 ← if b
             then tree.node h s
             else tree.node s h
    let at1 ← «at» / 2#usize
    ok (cont (iter1, at1, h1))

/-- [glaze::tree::check]: loop 0:
    Source: 'glaze/core/src/tree.rs' -/
@[rust_loop]
def _root_.glaze.tree.check_loop
  (iter : core.slice.iter.Iter (Array Std.U8 64#usize)) («at» : Std.Usize)
  (h : Array Std.U8 64#usize) :
  Result (Std.Usize × (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, at1, h1) => tree.check_loop.body iter1 at1 h1)
    (iter, «at», h)

/-- [glaze::tree::check]:
    Source: 'glaze/core/src/tree.rs' -/
def _root_.glaze.tree.check
  (root : Array Std.U8 64#usize) (leaf : Array Std.U8 64#usize) (i : Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) :
  Result Bool
  := do
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      path
  let («at», h) ← tree.check_loop iter i leaf
  if «at» = 0#usize
  then core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 h root
  else ok false

end glaze
