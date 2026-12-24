-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::tree::width]: loop body 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop_body]
def _root_.varve.tree.width_loop.body
  (count1 : Std.Usize) (w : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if w < count1
  then let w1 ← w * 2#usize
       ok (cont w1)
  else ok (done w)

/-- [varve::tree::width]: loop 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop]
def _root_.varve.tree.width_loop
  (count1 : Std.Usize) (w : Std.Usize) : Result Std.Usize := do
  loop
    (fun w1 => tree.width_loop.body count1 w1)
    w

/-- [varve::tree::width]:
    Source: 'varve/src/tree.rs' -/
@[reducible]
def _root_.varve.tree.width (count1 : Std.Usize) : Result Std.Usize := do
  tree.width_loop count1 1#usize

/-- [varve::tree::build]: loop body 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop_body]
def _root_.varve.tree.build_loop0.body
  (leaves : Slice (Array Std.U8 48#usize)) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some i =>
    let a ← Slice.index_usize leaves i
    let i1 ← w + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 48#usize)) nodes i1
    let nodes1 := index_mut_back a
    ok (cont (iter1, nodes1))

/-- [varve::tree::build]: loop 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop]
def _root_.varve.tree.build_loop0
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Slice (Array Std.U8 48#usize)) (w : Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, nodes1) => tree.build_loop0.body leaves w iter1 nodes1)
    (iter, nodes)

/-- [varve::tree::build]: loop body 1:
    Source: 'varve/src/tree.rs' -/
@[rust_loop_body]
def _root_.varve.tree.build_loop1.body
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some k =>
    let i ← w - k
    let i1 ← 2#usize * i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        48#usize)) nodes i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        48#usize)) nodes i3
    let a2 ← hash.node a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 48#usize)) nodes i
    let nodes1 := index_mut_back a2
    ok (cont (iter1, nodes1))

/-- [varve::tree::build]: loop 1:
    Source: 'varve/src/tree.rs' -/
@[rust_loop]
def _root_.varve.tree.build_loop1
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, nodes1) => tree.build_loop1.body w iter1 nodes1)
    (iter, nodes)

/-- [varve::tree::build]:
    Source: 'varve/src/tree.rs' -/
def _root_.varve.tree.build
  (leaves : Slice (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  let i := Slice.len leaves
  let w ← tree.width i
  let a := Array.repeat 48#usize 0#u8
  let i1 ← 2#usize * w
  let nodes ←
    alloc.vec.from_elem (core.clone.CloneArray 48#usize core.clone.CloneU8) a
      i1
  let i2 := Slice.len leaves
  let nodes1 ←
    tree.build_loop0 { start := 0#usize, «end» := i2 } leaves w nodes
  tree.build_loop1 { start := 1#usize, «end» := w } w nodes1

/-- [varve::tree::climb]: loop body 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop_body]
def _root_.varve.tree.climb_loop.body
  (path : Slice (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (top : Array Std.U8 48#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Array
    Std.U8 48#usize)) (Option (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => if i = 1#usize
            then ok (done (some top))
            else ok (done none)
  | some k =>
    if i <= 1#usize
    then ok (done none)
    else
      let i1 ← lift (i &&& 1#usize)
      let top1 ←
        if i1 = 0#usize
        then do
             let a ← Slice.index_usize path k
             hash.node top a
        else do
             let a ← Slice.index_usize path k
             hash.node a top
      let i2 ← i / 2#usize
      ok (cont (iter1, i2, top1))

/-- [varve::tree::climb]: loop 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop]
def _root_.varve.tree.climb_loop
  (iter : core.ops.range.Range Std.Usize)
  (path : Slice (Array Std.U8 48#usize)) (i : Std.Usize)
  (top : Array Std.U8 48#usize) :
  Result (Option (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, i1, top1) => tree.climb_loop.body path iter1 i1 top1)
    (iter, i, top)

/-- [varve::tree::climb]:
    Source: 'varve/src/tree.rs' -/
def _root_.varve.tree.climb
  (count1 : Std.Usize) (leaf : Std.Usize) (digest : Array Std.U8 48#usize)
  (path : Slice (Array Std.U8 48#usize)) :
  Result (Option (Array Std.U8 48#usize))
  := do
  let i ← tree.width count1
  let i1 ← i + leaf
  let i2 := Slice.len path
  tree.climb_loop { start := 0#usize, «end» := i2 } path i1 digest

/-- [varve::tree::path]: loop body 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop_body]
def _root_.varve.tree.path_loop.body
  (nodes : Slice (Array Std.U8 48#usize))
  (out : alloc.vec.Vec (Array Std.U8 48#usize)) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U8 48#usize)) × Std.Usize)
    (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  if i > 1#usize
  then
    let i1 ← lift (i ^^^ 1#usize)
    let a ← Slice.index_usize nodes i1
    let out1 ← alloc.vec.Vec.push out a
    let i2 ← i / 2#usize
    ok (cont (out1, i2))
  else ok (done out)

/-- [varve::tree::path]: loop 0:
    Source: 'varve/src/tree.rs' -/
@[rust_loop]
def _root_.varve.tree.path_loop
  (nodes : Slice (Array Std.U8 48#usize))
  (out : alloc.vec.Vec (Array Std.U8 48#usize)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (out1, i1) => tree.path_loop.body nodes out1 i1)
    (out, i)

/-- [varve::tree::path]:
    Source: 'varve/src/tree.rs' -/
def _root_.varve.tree.path
  (nodes : Slice (Array Std.U8 48#usize)) (leaf : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  let i := Slice.len nodes
  let i1 ← i / 2#usize
  let i2 ← i1 + leaf
  tree.path_loop nodes (alloc.vec.Vec.new (Array Std.U8 48#usize)) i2

end varve
