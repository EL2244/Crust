-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::pack::dot]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dot_loop.body
  (row : Slice Std.U32) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Slice.index_usize values i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i2 * i4
    let sum1 ← sum + i5
    let i6 ← i % 32#usize
    if i6 = 31#usize
    then
      let i7 ← mldsa.ring.reduce sum1
      let sum2 ← lift (UScalar.cast .U64 i7)
      ok (cont (iter1, sum2))
    else ok (cont (iter1, sum1))

/-- [gyre_helped::pack::dot]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dot_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (values : Slice Std.U32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => pack.dot_loop.body row values iter1 sum1)
    (iter, sum)

/-- [gyre_helped::pack::dot]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.dot
  (row : Slice Std.U32) (values : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len row
  let sum ← pack.dot_loop { start := 0#usize, «end» := i } row values 0#u64
  mldsa.ring.reduce sum

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::fits]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.fits_loop0.body
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some j =>
    let i ← pack.point j
    let nodes1 ← alloc.vec.Vec.push nodes i
    ok (cont (iter1, nodes1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::fits]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.fits_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, nodes1) => pack.Geometry.fits_loop0.body iter1 nodes1)
    (iter, nodes)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::fits]: loop body 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.fits_loop1.body
  (iter : core.ops.range.Range Std.Usize) (rest : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some j =>
    let i ← pack.point j
    let rest1 ← alloc.vec.Vec.push rest i
    ok (cont (iter1, rest1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::fits]: loop 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.fits_loop1
  (iter : core.ops.range.Range Std.Usize) (rest : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rest1) => pack.Geometry.fits_loop1.body iter1 rest1)
    (iter, rest)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::fits]: loop body 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.fits_loop2.body
  (points : Slice Std.U32) (degree : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some r =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) rows r
    let s := alloc.vec.Vec.deref v
    let i ← degree + 1#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) points
        { «end» := i }
    let i1 ← pack.dot s s1
    let i2 ← degree + 1#usize
    let i3 ← i2 + r
    let i4 ← Slice.index_usize points i3
    if i1 != i4
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::fits]: loop 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.fits_loop2
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (degree : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => pack.Geometry.fits_loop2.body points degree rows iter1
      ok2)
    (iter, ok1)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::fits]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.Geometry.fits
  (self : pack.Geometry) (points : Slice Std.U32) (degree : Std.Usize) :
  Result Bool
  := do
  let i ← degree + 1#usize
  if i >= self.m
  then ok true
  else
    let i1 ← degree + 1#usize
    let nodes := alloc.vec.Vec.with_capacity Std.U32 i1
    let i2 ← degree + 1#usize
    let nodes1 ←
      pack.Geometry.fits_loop0 { start := 0#usize, «end» := i2 } nodes
    let i3 ← self.m - degree
    let i4 ← i3 - 1#usize
    let rest := alloc.vec.Vec.with_capacity Std.U32 i4
    let i5 ← degree + 1#usize
    let rest1 ← pack.Geometry.fits_loop1 { start := i5, «end» := self.m } rest
    let s := alloc.vec.Vec.deref nodes1
    let s1 := alloc.vec.Vec.deref rest1
    let rows ← pack.weights s s1
    let i6 := alloc.vec.Vec.len rows
    pack.Geometry.fits_loop2 { start := 0#usize, «end» := i6 } points degree
      rows true

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::lanes]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.lanes_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (points : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v s
    let s1 := alloc.vec.Vec.deref v1
    let i ← pack.dot s1 points
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::lanes]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.lanes_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (points : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pack.Geometry.lanes_loop.body v points iter1 out1)
    (iter, out)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::lanes]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.Geometry.lanes
  (self : pack.Geometry) (points : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 self.k
  pack.Geometry.lanes_loop { start := 0#usize, «end» := self.k } self.to_lanes
    points out

/-- [gyre_helped::pack::listed]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.listed_loop.body
  (list : Slice Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let i1 ← Slice.index_usize list i
    if i1 = j
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [gyre_helped::pack::listed]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.listed_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (j : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => pack.listed_loop.body list j iter1 found1)
    (iter, found)

/-- [gyre_helped::pack::listed]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.listed (list : Slice Std.Usize) (j : Std.Usize) : Result Bool := do
  let i := Slice.len list
  pack.listed_loop { start := 0#usize, «end» := i } list j false

/-- [gyre_helped::pack::invert]: loop body 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some j =>
    if i = j
    then let row1 ← alloc.vec.Vec.push row 1#u32
         ok (cont (iter1, row1))
    else let row1 ← alloc.vec.Vec.push row 0#u32
         ok (cont (iter1, row1))

/-- [gyre_helped::pack::invert]: loop 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => pack.invert_loop0_loop0.body i iter1 row1)
    (iter, row)

/-- [gyre_helped::pack::invert]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop0.body
  (matrix : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let v ← Slice.index_usize matrix i
    let row ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
    let row1 ← pack.invert_loop0_loop0 { start := 0#usize, «end» := n } i row
    let a1 ← alloc.vec.Vec.push a row1
    ok (cont (iter1, a1))

/-- [gyre_helped::pack::invert]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop0
  (iter : core.ops.range.Range Std.Usize)
  (matrix : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, a1) => pack.invert_loop0.body matrix n iter1 a1)
    (iter, a)

/-- [gyre_helped::pack::invert]: loop body 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop1_loop0.body
  (n : Std.Usize) (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pivot : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pivot)
  | some r =>
    if pivot = n
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) a r
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
      if i != 0#u32
      then ok (cont (iter1, r))
      else ok (cont (iter1, pivot))
    else ok (cont (iter1, pivot))

/-- [gyre_helped::pack::invert]: loop 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (c : Std.Usize)
  (pivot : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, pivot1) => pack.invert_loop1_loop0.body n a c iter1 pivot1)
    (iter, pivot)

/-- [gyre_helped::pack::invert]: loop body 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop1_loop1.body
  (c : Std.Usize) (scale : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) a c
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
    let i1 ← mldsa.ring.mul i scale
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) a c
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 j
    let v2 := index_mut_back1 i1
    let a1 := index_mut_back v2
    ok (cont (iter1, a1))

/-- [gyre_helped::pack::invert]: loop 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (c : Std.Usize) (scale : Std.U32)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, a1) => pack.invert_loop1_loop1.body c scale iter1 a1)
    (iter, a)

/-- [gyre_helped::pack::invert]: loop body 6:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop1_loop2_loop0.body
  (c : Std.Usize) (r : Std.Usize) (f : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) a r
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) a c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 j
    let i2 ← mldsa.ring.mul f i1
    let i3 ← mldsa.ring.sub i i2
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) a r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v2 j
    let v3 := index_mut_back1 i3
    let a1 := index_mut_back v3
    ok (cont (iter1, a1))

/-- [gyre_helped::pack::invert]: loop 6:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop1_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (c : Std.Usize) (r : Std.Usize)
  (f : Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, a1) => pack.invert_loop1_loop2_loop0.body c r f iter1 a1)
    (iter, a)

/-- [gyre_helped::pack::invert]: loop body 5:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop1_loop2.body
  (n : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some r =>
    if r != c
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) a r
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
      if i != 0#u32
      then
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) a r
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            v1 c
        let i1 ← 2#usize * n
        let a1 ←
          pack.invert_loop1_loop2_loop0 { start := 0#usize, «end» := i1 } a c r
            f
        ok (cont (iter1, a1))
      else ok (cont (iter1, a))
    else ok (cont (iter1, a))

/-- [gyre_helped::pack::invert]: loop 5:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, a1) => pack.invert_loop1_loop2.body n c iter1 a1)
    (iter, a)

/-- [gyre_helped::pack::invert]: loop body 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop1.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (singular : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, singular))
  | some c =>
    let pivot ← pack.invert_loop1_loop0 { start := c, «end» := n } n a c n
    let (singular1, pivot1) ←
      if pivot = n
      then ok (true, c)
      else ok (singular, pivot)
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let s1 ← core.slice.Slice.swap s c pivot1
    let a1 := deref_mut_back s1
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) a1 c
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let scale ← field.inverse i
    let i1 ← 2#usize * n
    let a2 ←
      pack.invert_loop1_loop1 { start := 0#usize, «end» := i1 } a1 c scale
    let a3 ← pack.invert_loop1_loop2 { start := 0#usize, «end» := n } n a2 c
    ok (cont (iter1, a3, singular1))

/-- [gyre_helped::pack::invert]: loop 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (singular : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool)
  := do
  loop
    (fun (iter1, a1, singular1) => pack.invert_loop1.body n iter1 a1 singular1)
    (iter, a, singular)

/-- [gyre_helped::pack::invert]: loop body 7:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.invert_loop2.body
  (n : Std.Usize) (a : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) a i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := n }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [gyre_helped::pack::invert]: loop 7:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.invert_loop2
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => pack.invert_loop2.body n a iter1 out1)
    (iter, out)

/-- [gyre_helped::pack::invert]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.invert
  (matrix : Slice (alloc.vec.Vec Std.U32)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let n := Slice.len matrix
  let a := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) n
  let a1 ← pack.invert_loop0 { start := 0#usize, «end» := n } matrix n a
  let (a2, singular) ←
    pack.invert_loop1 { start := 0#usize, «end» := n } n a1 false
  if singular
  then ok none
  else
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) n
    let out1 ← pack.invert_loop2 { start := 0#usize, «end» := n } n a2 out
    ok (some out1)

/-- [gyre_helped::pack::dealer_tables]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop0.body
  (i : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (seeds : alloc.vec.Vec Std.Usize) (nodes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seeds, nodes))
  | some step =>
    let i1 ← i + step
    let i2 ← i1 % m
    let seeds1 ← alloc.vec.Vec.push seeds i2
    let i3 ← i + step
    let i4 ← i3 % m
    let i5 ← pack.point i4
    let nodes1 ← alloc.vec.Vec.push nodes i5
    ok (cont (iter1, seeds1, nodes1))

/-- [gyre_helped::pack::dealer_tables]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (m : Std.Usize)
  (seeds : alloc.vec.Vec Std.Usize) (nodes : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, seeds1, nodes1) => pack.dealer_tables_loop0.body i m iter1
      seeds1 nodes1)
    (iter, seeds, nodes)

/-- [gyre_helped::pack::dealer_tables]: loop body 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop1.body
  (seeds : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let s := alloc.vec.Vec.deref seeds
    let b ← pack.listed s j
    if b
    then
      let rows1 ← alloc.vec.Vec.push rows (alloc.vec.Vec.new Std.U32)
      ok (cont (iter1, rows1))
    else
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) all j
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
      let rows1 ← alloc.vec.Vec.push rows v1
      ok (cont (iter1, rows1))

/-- [gyre_helped::pack::dealer_tables]: loop 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop1
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => pack.dealer_tables_loop1.body seeds all iter1 rows1)
    (iter, rows)

/-- [gyre_helped::pack::dealer_tables]: loop body 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop2.body
  (i : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (unknown : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unknown)
  | some step =>
    let i1 ← i + step
    let i2 ← i1 % m
    let unknown1 ← alloc.vec.Vec.push unknown i2
    ok (cont (iter1, unknown1))

/-- [gyre_helped::pack::dealer_tables]: loop 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (m : Std.Usize)
  (unknown : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, unknown1) => pack.dealer_tables_loop2.body i m iter1 unknown1)
    (iter, unknown)

/-- [gyre_helped::pack::dealer_tables]: loop body 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop3_loop0.body
  (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some u =>
    let v ← Slice.index_usize to_lanes s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        unknown u
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let row1 ← alloc.vec.Vec.push row i1
    ok (cont (iter1, row1))

/-- [gyre_helped::pack::dealer_tables]: loop 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize) (s : Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => pack.dealer_tables_loop3_loop0.body to_lanes unknown
      s iter1 row1)
    (iter, row)

/-- [gyre_helped::pack::dealer_tables]: loop body 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop3.body
  (k : Std.Usize) (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (square : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done square)
  | some s =>
    let row := alloc.vec.Vec.with_capacity Std.U32 k
    let row1 ←
      pack.dealer_tables_loop3_loop0 { start := 0#usize, «end» := k } to_lanes
        unknown s row
    let square1 ← alloc.vec.Vec.push square row1
    ok (cont (iter1, square1))

/-- [gyre_helped::pack::dealer_tables]: loop 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop3
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize)
  (square : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, square1) => pack.dealer_tables_loop3.body k to_lanes unknown
      iter1 square1)
    (iter, square)

/-- [gyre_helped::pack::dealer_tables]: loop body 7:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop4_loop0_loop0.body
  (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (inv : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (u : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) inv u
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v s
    let v1 ← Slice.index_usize to_lanes s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 j
    let i2 ← mldsa.ring.mul i i1
    let sum1 ← mldsa.ring.add sum i2
    ok (cont (iter1, sum1))

/-- [gyre_helped::pack::dealer_tables]: loop 7:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop4_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (inv : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (u : Std.Usize) (j : Std.Usize)
  (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => pack.dealer_tables_loop4_loop0_loop0.body to_lanes
      inv u j iter1 sum1)
    (iter, sum)

/-- [gyre_helped::pack::dealer_tables]: loop body 6:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop4_loop0.body
  (k : Std.Usize) (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize)
  (inv : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some j =>
    let s := alloc.vec.Vec.deref unknown
    let b ← pack.listed s j
    if b
    then ok (cont (iter1, row))
    else
      let sum ←
        pack.dealer_tables_loop4_loop0_loop0 { start := 0#usize, «end» := k }
          to_lanes inv u j 0#u32
      let i ← field.neg sum
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          row j
      let row1 := index_mut_back i
      ok (cont (iter1, row1))

/-- [gyre_helped::pack::dealer_tables]: loop 6:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize)
  (inv : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (u : Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => pack.dealer_tables_loop4_loop0.body k to_lanes
      unknown inv u iter1 row1)
    (iter, row)

/-- [gyre_helped::pack::dealer_tables]: loop body 5:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.dealer_tables_loop4.body
  (m : Std.Usize) (k : Std.Usize) (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize)
  (inv : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some u =>
    let row ← alloc.vec.from_elem core.clone.CloneU32 0#u32 m
    let row1 ←
      pack.dealer_tables_loop4_loop0 { start := 0#usize, «end» := m } k
        to_lanes unknown inv u row
    let rows1 ← alloc.vec.Vec.push rows row1
    ok (cont (iter1, rows1))

/-- [gyre_helped::pack::dealer_tables]: loop 5:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.dealer_tables_loop4
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (k : Std.Usize)
  (to_lanes : Slice (alloc.vec.Vec Std.U32))
  (unknown : alloc.vec.Vec Std.Usize)
  (inv : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => pack.dealer_tables_loop4.body m k to_lanes unknown
      inv iter1 rows1)
    (iter, rows)

/-- [gyre_helped::pack::dealer_tables]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.dealer_tables
  (t : pack.Tables) (i : Std.Usize) (m : Std.Usize) (d : Std.Usize)
  (k : Std.Usize) (points : Slice Std.U32)
  (to_lanes : Slice (alloc.vec.Vec Std.U32)) :
  Result (Bool × pack.Tables)
  := do
  let i1 ← d + 1#usize
  let seeds := alloc.vec.Vec.with_capacity Std.Usize i1
  let i2 ← d + 1#usize
  let nodes := alloc.vec.Vec.with_capacity Std.U32 i2
  let i3 ← d + 2#usize
  let (seeds1, nodes1) ←
    pack.dealer_tables_loop0 { start := 1#usize, «end» := i3 } i m seeds nodes
  let s := alloc.vec.Vec.deref nodes1
  let all ← pack.weights s points
  let rows := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) m
  let rows1 ←
    pack.dealer_tables_loop1 { start := 0#usize, «end» := m } seeds1 all rows
  let v ← alloc.vec.Vec.push t.seeded seeds1
  let v1 ← alloc.vec.Vec.push t.fill rows1
  let unknown := alloc.vec.Vec.with_capacity Std.Usize k
  let unknown1 ←
    pack.dealer_tables_loop2 { start := 0#usize, «end» := k } i m unknown
  let square := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) k
  let square1 ←
    pack.dealer_tables_loop3 { start := 0#usize, «end» := k } k to_lanes
      unknown1 square
  let s1 := alloc.vec.Vec.deref square1
  let o ← pack.invert s1
  match o with
  | none => ok (false, { t with seeded := v, fill := v1 })
  | some inv =>
    let rows2 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) k
    let rows3 ←
      pack.dealer_tables_loop4 { start := 0#usize, «end» := k } m k to_lanes
        unknown1 inv rows2
    let v2 ← alloc.vec.Vec.push t.solved unknown1
    let v3 ← alloc.vec.Vec.push t.cover rows3
    ok (true, { seeded := v, fill := v1, solved := v2, cover := v3 })

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop body 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let i ← pack.point j
    let points1 ← alloc.vec.Vec.push points i
    ok (cont (iter1, points1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop 0:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.new_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, points1) => pack.Geometry.new_loop0.body iter1 points1)
    (iter, points)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop body 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.new_loop1.body
  (iter : core.ops.range.Range Std.Usize) (lanes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some s =>
    let i ← pack.lane s
    let lanes1 ← alloc.vec.Vec.push lanes i
    ok (cont (iter1, lanes1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop 1:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.new_loop1
  (iter : core.ops.range.Range Std.Usize) (lanes : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, lanes1) => pack.Geometry.new_loop1.body iter1 lanes1)
    (iter, lanes)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop body 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.new_loop2.body
  (m : Std.Usize) (k : Std.Usize) (d : Std.Usize)
  (points : alloc.vec.Vec Std.U32)
  (to_lanes : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (tables : pack.Tables) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Tables × Bool)
    (pack.Tables × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tables, ok1))
  | some i =>
    let s := alloc.vec.Vec.deref points
    let s1 := alloc.vec.Vec.deref to_lanes
    let (b, tables1) ← pack.dealer_tables tables i m d k s s1
    if b
    then ok (cont (iter1, tables1, ok1))
    else ok (cont (iter1, tables1, false))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop 2:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.new_loop2
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (k : Std.Usize)
  (d : Std.Usize) (points : alloc.vec.Vec Std.U32)
  (to_lanes : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (tables : pack.Tables)
  (ok1 : Bool) :
  Result (pack.Tables × Bool)
  := do
  loop
    (fun (iter1, tables1, ok2) => pack.Geometry.new_loop2.body m k d points
      to_lanes iter1 tables1 ok2)
    (iter, tables, ok1)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop body 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.new_loop3_loop0.body
  (o : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done row)
  | some i =>
    let i1 ← pack.point i
    let i2 ← lift (UScalar.cast .U32 o)
    let i3 ← field.pow i1 i2
    let row1 ← alloc.vec.Vec.push row i3
    ok (cont (iter1, row1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop 4:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.new_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (o : Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => pack.Geometry.new_loop3_loop0.body o iter1 row1)
    (iter, row)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop body 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.pack.Geometry.new_loop3.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (extract : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done extract)
  | some o1 =>
    let row := alloc.vec.Vec.with_capacity Std.U32 m
    let row1 ←
      pack.Geometry.new_loop3_loop0 { start := 0#usize, «end» := m } o1 row
    let extract1 ← alloc.vec.Vec.push extract row1
    ok (cont (iter1, extract1))

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]: loop 3:
    Source: 'gyre-helped/src/pack.rs' -/
@[rust_loop]
def _root_.gyre_helped.pack.Geometry.new_loop3
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (extract : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, extract1) => pack.Geometry.new_loop3.body m iter1 extract1)
    (iter, extract)

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::new]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.Geometry.new
  (m : Std.Usize) (h : Std.Usize) (k : Std.Usize) :
  Result (Option pack.Geometry)
  := do
  if m < 2#usize
  then ok none
  else
    if m > key.MOST_HELPERS
    then ok none
    else
      if h > m
      then ok none
      else
        if k = 0#usize
        then ok none
        else
          let i ← h + 1#usize
          if k > i
          then ok none
          else
            let i1 ← h + k
            let i2 ← i1 - 1#usize
            let i3 ← 2#usize * i2
            if i3 >= m
            then ok none
            else
              let i4 ← h + k
              let d ← i4 - 1#usize
              let points := alloc.vec.Vec.with_capacity Std.U32 m
              let points1 ←
                pack.Geometry.new_loop0 { start := 0#usize, «end» := m } points
              let lanes := alloc.vec.Vec.with_capacity Std.U32 k
              let lanes1 ←
                pack.Geometry.new_loop1 { start := 0#usize, «end» := k } lanes
              let s := alloc.vec.Vec.deref points1
              let s1 := alloc.vec.Vec.deref lanes1
              let to_lanes ← pack.weights s s1
              let s2 := alloc.vec.Vec.deref lanes1
              let s3 := alloc.vec.Vec.deref points1
              let to_points ← pack.weights s2 s3
              let (tables, ok1) ←
                pack.Geometry.new_loop2 { start := 0#usize, «end» := m } m k d
                  points1 to_lanes
                  {
                    seeded := (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)),
                    fill :=
                      (alloc.vec.Vec.new
                        (alloc.vec.Vec
                        (alloc.vec.Vec
                        Std.U32))),
                    solved := (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)),
                    cover :=
                      (alloc.vec.Vec.new
                        (alloc.vec.Vec
                        (alloc.vec.Vec
                        Std.U32)))
                  } true
              if ok1
              then
                let i5 ← m - h
                let extract :=
                  alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i5
                let i6 ← m - h
                let extract1 ←
                  pack.Geometry.new_loop3 { start := 0#usize, «end» := i6 } m
                    extract
                ok (some
                  {
                    m,
                    h,
                    k,
                    d,
                    to_lanes,
                    to_points,
                    seeded := tables.seeded,
                    fill := tables.fill,
                    solved := tables.solved,
                    cover := tables.cover,
                    extract := extract1
                  })
              else ok none

/-- [gyre_helped::pack::{gyre_helped::pack::Geometry}::at]:
    Source: 'gyre-helped/src/pack.rs' -/
def _root_.gyre_helped.pack.Geometry.at
  (self : pack.Geometry) (j : Std.Usize) (lanes : Slice Std.U32) :
  Result Std.U32
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) self.to_points j
  let s := alloc.vec.Vec.deref v
  pack.dot s lanes

end gyre_helped
