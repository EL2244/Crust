-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
import Rust.GyreHelped.Funs.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::pack::weights]: loop body 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.weights_loop0_loop0.body
  (nodes : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (den : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done den)
  | some j =>
    if j != i
    then
      let i1 ← Slice.index_usize nodes i
      let i2 ← Slice.index_usize nodes j
      let i3 ← mldsa.ring.sub i1 i2
      let den1 ← mldsa.ring.mul den i3
      ok (cont (iter1, den1))
    else ok (cont (iter1, den))

/-- [gyre_helped::pack::weights]: loop 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32)
  (i : Std.Usize) (den : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, den1) => pack.weights_loop0_loop0.body nodes i iter1 den1)
    (iter, den)

/-- [gyre_helped::pack::weights]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.weights_loop0.body
  (nodes : Slice Std.U32) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (denominators : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done denominators)
  | some i =>
    let den ←
      pack.weights_loop0_loop0 { start := 0#usize, «end» := n } nodes i 1#u32
    let i1 ← field.inverse den
    let denominators1 ← alloc.vec.Vec.push denominators i1
    ok (cont (iter1, denominators1))

/-- [gyre_helped::pack::weights]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32)
  (n : Std.Usize) (denominators : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, denominators1) => pack.weights_loop0.body nodes n iter1
      denominators1)
    (iter, denominators)

/-- [gyre_helped::pack::weights]: loop body 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.weights_loop1_loop0.body
  (nodes : Slice Std.U32) (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (at_node : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done at_node)
  | some i =>
    let i1 ← Slice.index_usize nodes i
    if i1 = x
    then ok (cont (iter1, i))
    else ok (cont (iter1, at_node))

/-- [gyre_helped::pack::weights]: loop 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.weights_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32) (x : Std.U32)
  (at_node : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at_node1) => pack.weights_loop1_loop0.body nodes x iter1
      at_node1)
    (iter, at_node)

/-- [gyre_helped::pack::weights]: loop body 5:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.weights_loop1_loop1_loop0.body
  (nodes : Slice Std.U32) (x : Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (num : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done num)
  | some j =>
    if j != i
    then
      let i1 ← Slice.index_usize nodes j
      let i2 ← mldsa.ring.sub x i1
      let num1 ← mldsa.ring.mul num i2
      ok (cont (iter1, num1))
    else ok (cont (iter1, num))

/-- [gyre_helped::pack::weights]: loop 5:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.weights_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32) (x : Std.U32)
  (i : Std.Usize) (num : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, num1) => pack.weights_loop1_loop1_loop0.body nodes x i iter1
      num1)
    (iter, num)

/-- [gyre_helped::pack::weights]: loop body 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.weights_loop1_loop1.body
  (nodes : Slice Std.U32) (n : Std.Usize)
  (denominators : alloc.vec.Vec Std.U32) (x : Std.U32) (at_node : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    if at_node < n
    then
      if i = at_node
      then let row1 ← alloc.vec.Vec.push row 1#u32
           ok (cont (iter1, row1))
      else let row1 ← alloc.vec.Vec.push row 0#u32
           ok (cont (iter1, row1))
    else
      let num ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          denominators i
      let num1 ←
        pack.weights_loop1_loop1_loop0 { start := 0#usize, «end» := n } nodes x
          i num
      let row1 ← alloc.vec.Vec.push row num1
      ok (cont (iter1, row1))

/-- [gyre_helped::pack::weights]: loop 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.weights_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32)
  (n : Std.Usize) (denominators : alloc.vec.Vec Std.U32) (x : Std.U32)
  (row : alloc.vec.Vec Std.U32) (at_node : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => pack.weights_loop1_loop1.body nodes n denominators x
      at_node iter1 row1)
    (iter, row)

/-- [gyre_helped::pack::weights]: loop body 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.weights_loop1.body
  (nodes : Slice Std.U32) (targets : Slice Std.U32) (n : Std.Usize)
  (denominators : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let x ← Slice.index_usize targets t
    let row := alloc.vec.Vec.with_capacity Std.U32 n
    let at_node ←
      pack.weights_loop1_loop0 { start := 0#usize, «end» := n } nodes x n
    let row1 ←
      pack.weights_loop1_loop1 { start := 0#usize, «end» := n } nodes n
        denominators x row at_node
    let out1 ← alloc.vec.Vec.push out row1
    ok (cont (iter1, out1))

/-- [gyre_helped::pack::weights]: loop 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.weights_loop1
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32)
  (targets : Slice Std.U32) (n : Std.Usize)
  (denominators : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => pack.weights_loop1.body nodes targets n denominators
      iter1 out1)
    (iter, out)

/-- [gyre_helped::pack::weights]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.weights
  (nodes : Slice Std.U32) (targets : Slice Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let n := Slice.len nodes
  let denominators := alloc.vec.Vec.with_capacity Std.U32 n
  let denominators1 ←
    pack.weights_loop0 { start := 0#usize, «end» := n } nodes n denominators
  let i := Slice.len targets
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let i1 := Slice.len targets
  pack.weights_loop1 { start := 0#usize, «end» := i1 } nodes targets n
    denominators1 out

/-- [gyre_helped::pack::lane]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.lane (s : Std.Usize) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 s)
  let i1 ← mldsa.ring.Q - i
  i1 % mldsa.ring.Q

/-- [gyre_helped::pack::point]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.point (j : Std.Usize) : Result Std.U32 := do
  let i ← j + 1#usize
  ok (UScalar.cast .U32 i)

end gyre_helped
