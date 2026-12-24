-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::points::inverse]: loop body 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.points.inverse_loop.body
  (iter : core.ops.range.Range Std.U32) (out : Std.U32) (power : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some bit =>
    let i ← mldsa.ring.Q - 2#u32
    let i1 ← i >>> bit
    let i2 ← lift (i1 &&& 1#u32)
    let out1 ← if i2 = 1#u32
               then mldsa.ring.mul out power
               else ok out
    let power1 ← mldsa.ring.mul power power
    ok (cont (iter1, out1, power1))

/-- [glaze_keygen::points::inverse]: loop 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop]
def _root_.glaze_keygen.points.inverse_loop
  (iter : core.ops.range.Range Std.U32) (out : Std.U32) (power : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1, power1) => points.inverse_loop.body iter1 out1 power1)
    (iter, out, power)

/-- [glaze_keygen::points::inverse]:
    Source: 'glaze/keygen/src/points.rs' -/
@[reducible]
def _root_.glaze_keygen.points.inverse (a : Std.U32) : Result Std.U32 := do
  points.inverse_loop { start := 0#u32, «end» := 23#u32 } 1#u32 a

/-- [glaze_keygen::points::factors]: loop body 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.points.factors_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some u =>
    let i1 ← u + 1#u32
    let i2 ← lift (UScalar.cast .U32 i)
    let i3 ← i2 + 1#u32
    let i4 ← mldsa.ring.sub i1 i3
    let i5 ← u + 1#u32
    let i6 ← points.inverse i5
    let i7 ← mldsa.ring.mul i4 i6
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1))

/-- [glaze_keygen::points::factors]: loop 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop]
def _root_.glaze_keygen.points.factors_loop
  (iter : core.ops.range.Range Std.U32) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => points.factors_loop.body i iter1 out1)
    (iter, out)

/-- [glaze_keygen::points::factors]:
    Source: 'glaze/keygen/src/points.rs' -/
def _root_.glaze_keygen.points.factors
  (n : Std.Usize) (i : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  let i1 ← lift (UScalar.cast .U32 n)
  points.factors_loop { start := 0#u32, «end» := i1 } i out

/-- [glaze_keygen::points::weight]: loop body 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.points.weight_loop.body
  (factors : Slice Std.U32) (holders : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i ← holders >>> u
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then
      let i2 ← Slice.index_usize factors u
      let out1 ← mldsa.ring.mul out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_keygen::points::weight]: loop 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop]
def _root_.glaze_keygen.points.weight_loop
  (iter : core.ops.range.Range Std.Usize) (factors : Slice Std.U32)
  (holders : Std.U32) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => points.weight_loop.body factors holders iter1 out1)
    (iter, out)

/-- [glaze_keygen::points::weight]:
    Source: 'glaze/keygen/src/points.rs' -/
def _root_.glaze_keygen.points.weight
  (factors : Slice Std.U32) (holders : Std.U32) : Result Std.U32 := do
  let i := Slice.len factors
  points.weight_loop { start := 0#usize, «end» := i } factors holders 1#u32

/-- [glaze_keygen::points::add_times]: loop body 1:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.points.add_times_loop0_loop0.body
  (w : Std.U32) («from» : Slice (Array Std.U32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let a ← Slice.index_usize «to» j
    let i ← Array.index_usize a c
    let a1 ← Slice.index_usize «from» j
    let i1 ← Array.index_usize a1 c
    let i2 ← mldsa.ring.mul w i1
    let i3 ← mldsa.ring.add i i2
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» j
    let a3 ← Array.update a2 c i3
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::points::add_times]: loop 1:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop]
def _root_.glaze_keygen.points.add_times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) (w : Std.U32)
  («from» : Slice (Array Std.U32 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, to1) => points.add_times_loop0_loop0.body w «from» j iter1
      to1)
    (iter, «to»)

/-- [glaze_keygen::points::add_times]: loop body 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.points.add_times_loop0.body
  (w : Std.U32) («from» : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let to1 ←
      points.add_times_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        «to» w «from» j
    ok (cont (iter1, to1))

/-- [glaze_keygen::points::add_times]: loop 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop]
def _root_.glaze_keygen.points.add_times_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) (w : Std.U32)
  («from» : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, to1) => points.add_times_loop0.body w «from» iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::points::add_times]:
    Source: 'glaze/keygen/src/points.rs' -/
def _root_.glaze_keygen.points.add_times
  («to» : Slice (Array Std.U32 256#usize)) (w : Std.U32)
  («from» : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len «to»
  points.add_times_loop0 { start := 0#usize, «end» := i } «to» w «from»

/-- [glaze_keygen::points::basis]: loop body 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.points.basis_loop.body
  (u : Std.U32) (x : Std.U32) (iter : core.ops.range.Range Std.U32)
  (w : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done w)
  | some v =>
    if v != u
    then
      let i ← v + 1#u32
      let i1 ← mldsa.ring.sub x i
      let i2 ← mldsa.ring.sub u v
      let i3 ← points.inverse i2
      let i4 ← mldsa.ring.mul i1 i3
      let w1 ← mldsa.ring.mul w i4
      ok (cont (iter1, w1))
    else ok (cont (iter1, w))

/-- [glaze_keygen::points::basis]: loop 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop]
def _root_.glaze_keygen.points.basis_loop
  (iter : core.ops.range.Range Std.U32) (u : Std.U32) (x : Std.U32)
  (w : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, w1) => points.basis_loop.body u x iter1 w1)
    (iter, w)

/-- [glaze_keygen::points::basis]:
    Source: 'glaze/keygen/src/points.rs' -/
@[reducible]
def _root_.glaze_keygen.points.basis
  (t : Std.U32) (u : Std.U32) (x : Std.U32) : Result Std.U32 := do
  points.basis_loop { start := 0#u32, «end» := t } u x 1#u32

/-- [glaze_keygen::points::through]: loop body 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.points.through_loop.body
  (vectors : Slice (alloc.vec.Vec (Array Std.U32 256#usize))) (t : Std.Usize)
  (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← lift (UScalar.cast .U32 t)
    let i1 ← lift (UScalar.cast .U32 u)
    let i2 ← points.basis i i1 x
    let v ← Slice.index_usize vectors u
    let s1 := alloc.vec.Vec.deref v
    let s2 ← points.add_times s i2 s1
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [glaze_keygen::points::through]: loop 0:
    Source: 'glaze/keygen/src/points.rs' -/
@[rust_loop]
def _root_.glaze_keygen.points.through_loop
  (iter : core.ops.range.Range Std.Usize)
  (vectors : Slice (alloc.vec.Vec (Array Std.U32 256#usize))) (t : Std.Usize)
  (x : Std.U32) (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => points.through_loop.body vectors t x iter1 out1)
    (iter, out)

/-- [glaze_keygen::points::through]:
    Source: 'glaze/keygen/src/points.rs' -/
def _root_.glaze_keygen.points.through
  (vectors : Slice (alloc.vec.Vec (Array Std.U32 256#usize))) (t : Std.Usize)
  (x : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let v ← Slice.index_usize vectors 0#usize
  let i := alloc.vec.Vec.len v
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  points.through_loop { start := 0#usize, «end» := t } vectors t x out

end glaze_keygen
