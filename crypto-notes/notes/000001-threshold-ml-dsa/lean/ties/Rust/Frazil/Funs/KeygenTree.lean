-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::keygen::tree::{impl core::ops::drop::Drop for frazil::keygen::tree::Tree}::drop]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.Tree.Insts.CoreOpsDropDrop.drop
  (self : keygen.tree.Tree) : Result keygen.tree.Tree := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
      self.nodes
  ok { self with nodes := v }

/-- Trait implementation: [frazil::keygen::tree::{impl core::ops::drop::Drop for frazil::keygen::tree::Tree}]
    Source: 'frazil/src/keygen/tree.rs' -/
@[reducible]
def _root_.frazil.keygen.tree.Tree.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.tree.Tree := {
  drop := keygen.tree.Tree.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::keygen::tree::products]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.products (width : Std.Usize) : Result Std.Usize := do
  let i ← width / 2#usize
  let i1 ← 2#usize * i
  i1 - 1#usize

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::new]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.Tree.new
  (width : Std.Usize) (count : Std.Usize) : Result keygen.tree.Tree := do
  let i ← width * count
  let v := alloc.vec.Vec.with_capacity (Array Std.U64 2#usize) i
  ok { width, nodes := v }

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::add]: loop body 0:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.tree.Tree.add_loop.body
  (bits : Slice Std.U64) (y : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize))) (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize bits i
    let other ← seed_engine.large.sub 1#u64 i1
    let i2 ← y >>> i
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let i4 ← Slice.index_usize bits i
      let v1 ←
        alloc.vec.Vec.push v (Array.make 2#usize [ other, i4 ] : Array Std.U64
          2#usize)
      ok (cont (iter1, v1))
    else
      let v1 ←
        alloc.vec.Vec.push v (Array.make 2#usize [ 0#u64, other ] : Array
          Std.U64 2#usize)
      ok (cont (iter1, v1))

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::add]: loop 0:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop]
def _root_.frazil.keygen.tree.Tree.add_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) (bits : Slice Std.U64)
  (y : Std.U64) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, v1) => keygen.tree.Tree.add_loop.body bits y iter1 v1)
    (iter, v)

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::add]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.Tree.add
  (self : keygen.tree.Tree) (bits : Slice Std.U64) (y : Std.U64) :
  Result keygen.tree.Tree
  := do
  let v ←
    keygen.tree.Tree.add_loop { start := 0#usize, «end» := self.width }
      self.nodes bits y
  ok { self with nodes := v }

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::pair]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.Tree.pair
  (self : keygen.tree.Tree) (c : Std.Usize) (i : Std.Usize)
  (out : keygen.tree.Forms) :
  Result keygen.tree.Forms
  := do
  let i1 ← c * self.width
  let i2 ← 2#usize * i
  let i3 ← i1 + i2
  let low ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      2#usize)) self.nodes i3
  let i4 ← c * self.width
  let i5 ← 2#usize * i
  let i6 ← i4 + i5
  let i7 ← i6 + 1#usize
  let high ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      2#usize)) self.nodes i7
  let i8 ← Array.index_usize high 1#usize
  let v ← alloc.vec.Vec.push out.left i8
  let i9 ← Array.index_usize low 0#usize
  let v1 ← alloc.vec.Vec.push out.right i9
  let i10 ← Array.index_usize high 0#usize
  let v2 ← alloc.vec.Vec.push out.linear i10
  if i > 0#usize
  then
    let i11 ← Array.index_usize high 1#usize
    let v3 ← alloc.vec.Vec.push v i11
    let i12 ← Array.index_usize low 1#usize
    let v4 ← alloc.vec.Vec.push v1 i12
    let v5 ← alloc.vec.Vec.push v2 0#u64
    ok { left := v3, right := v4, linear := v5 }
  else ok { left := v, right := v1, linear := v2 }

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::forms]: loop body 1:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.tree.Tree.forms_loop0_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U64 2#usize)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : keygen.tree.Forms) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.tree.Forms)
    keygen.tree.Forms)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let out1 ← keygen.tree.Tree.pair { width := i, nodes := v } c i1 out
    ok (cont (iter1, out1))

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::forms]: loop 1:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop]
def _root_.frazil.keygen.tree.Tree.forms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) (out : keygen.tree.Forms)
  (c : Std.Usize) :
  Result keygen.tree.Forms
  := do
  loop
    (fun (iter1, out1) => keygen.tree.Tree.forms_loop0_loop0.body i v c iter1
      out1)
    (iter, out)

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::forms]: loop body 0:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.tree.Tree.forms_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U64 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : keygen.tree.Forms) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.tree.Forms)
    keygen.tree.Forms)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← i / 2#usize
    let out1 ←
      keygen.tree.Tree.forms_loop0_loop0 { start := 0#usize, «end» := i1 } i v
        out c
    ok (cont (iter1, out1))

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::forms]: loop 0:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop]
def _root_.frazil.keygen.tree.Tree.forms_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) (out : keygen.tree.Forms) :
  Result keygen.tree.Forms
  := do
  loop
    (fun (iter1, out1) => keygen.tree.Tree.forms_loop0.body i v iter1 out1)
    (iter, out)

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::forms]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.Tree.forms
  (self : keygen.tree.Tree) : Result keygen.tree.Forms := do
  let i := alloc.vec.Vec.len self.nodes
  let i1 ← i / self.width
  let i2 ← keygen.tree.products self.width
  let count ← i1 * i2
  let left := alloc.vec.Vec.with_capacity Std.U64 count
  let right := alloc.vec.Vec.with_capacity Std.U64 count
  let v := alloc.vec.Vec.with_capacity Std.U64 count
  let i3 := alloc.vec.Vec.len self.nodes
  let i4 ← i3 / self.width
  keygen.tree.Tree.forms_loop0 { start := 0#usize, «end» := i4 } self.width
    self.nodes { left, right, linear := v }

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::joined]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.Tree.joined
  (self : keygen.tree.Tree) (kept : Slice Std.U64) (c : Std.Usize)
  (i : Std.Usize) :
  Result (Array Std.U64 2#usize)
  := do
  let i1 ← keygen.tree.products self.width
  let «at» ← c * i1
  let i2 ← 2#usize * i
  let i3 ← i2 + 1#usize
  if i3 = self.width
  then
    let i4 ← c * self.width
    let i5 ← 2#usize * i
    let i6 ← i4 + i5
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      2#usize)) self.nodes i6
  else
    if i = 0#usize
    then
      let i4 ← Slice.index_usize kept «at»
      ok (Array.make 2#usize [ i4, 0#u64 ])
    else
      let i4 ← 2#usize * i
      let i5 ← «at» + i4
      let i6 ← i5 - 1#usize
      let i7 ← Slice.index_usize kept i6
      let i8 ← 2#usize * i
      let i9 ← «at» + i8
      let i10 ← Slice.index_usize kept i9
      ok (Array.make 2#usize [ i7, i10 ])

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::take]: loop body 1:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.tree.Tree.take_loop0_loop0.body
  (i : Std.Usize) (kept : Slice Std.U64) (next : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize))) (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i1 =>
    let node ← keygen.tree.Tree.joined { width := i, nodes := v } kept c i1
    let i2 ← c * next
    let i3 ← i2 + i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 2#usize)) v i3
    let v1 := index_mut_back node
    ok (cont (iter1, v1))

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::take]: loop 1:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop]
def _root_.frazil.keygen.tree.Tree.take_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) (kept : Slice Std.U64)
  (next : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, v1) => keygen.tree.Tree.take_loop0_loop0.body i kept next c
      iter1 v1)
    (iter, v)

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::take]: loop body 0:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.tree.Tree.take_loop0.body
  (i : Std.Usize) (kept : Slice Std.U64) (next : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize))) (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let v1 ←
      keygen.tree.Tree.take_loop0_loop0 { start := 0#usize, «end» := next } i v
        kept next c
    ok (cont (iter1, v1))

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::take]: loop 0:
    Source: 'frazil/src/keygen/tree.rs' -/
@[rust_loop]
def _root_.frazil.keygen.tree.Tree.take_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) (kept : Slice Std.U64)
  (next : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, v1) => keygen.tree.Tree.take_loop0.body i kept next iter1 v1)
    (iter, v)

/-- [frazil::keygen::tree::{frazil::keygen::tree::Tree}::take]:
    Source: 'frazil/src/keygen/tree.rs' -/
def _root_.frazil.keygen.tree.Tree.take
  (self : keygen.tree.Tree) (kept : Slice Std.U64) :
  Result keygen.tree.Tree
  := do
  let next ← core.num.Usize.div_ceil self.width 2#usize
  let i := alloc.vec.Vec.len self.nodes
  let count ← i / self.width
  let v ←
    keygen.tree.Tree.take_loop0 { start := 0#usize, «end» := count } 
      self.width self.nodes kept next
  let i1 ← count * next
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      (Array Std.U64 2#usize)) v { start := i1 }
  let a := Array.repeat 2#usize 0#u64
  let s1 ←
    core.slice.Slice.fill (core.clone.CloneArray 2#usize core.clone.CloneU64) s
      a
  let v1 := index_mut_back s1
  let i2 ← count * next
  let v2 ← alloc.vec.Vec.truncate Global v1 i2
  ok { width := next, nodes := v2 }

end frazil
