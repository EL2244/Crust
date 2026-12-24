-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::values::same]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.same_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some k =>
    let i ← Slice.index_usize a k
    let i1 ← Slice.index_usize b k
    let i2 ← lift (i ^^^ i1)
    let differ1 ← lift (differ ||| i2)
    ok (cont (iter1, differ1))

/-- [freshet::prepare::values::same]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (differ : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, differ1) => prepare.values.same_loop.body a b iter1 differ1)
    (iter, differ)

/-- [freshet::prepare::values::same]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.same
  (a : Slice Std.U32) (b : Slice Std.U32) : Result Bool := do
  let i := Slice.len a
  let differ ←
    prepare.values.same_loop { start := 0#usize, «end» := i } a b 0#u32
  ct.open core.core.marker.CopyBool (differ = 0#u32)

/-- [freshet::prepare::values::score]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.score_loop.body
  (values : Slice Std.U32) (width : Std.Usize) (weights : Slice Std.U32)
  (total : Std.U32) («at» : Std.Usize) :
  Result (ControlFlow (Std.U32 × Std.Usize) Std.U32)
  := do
  let i := Slice.len values
  if «at» < i
  then
    let i1 := Slice.len values
    let i2 ← i1 - «at»
    let len ←
      if i2 < width
      then let i3 := Slice.len values
           i3 - «at»
      else ok width
    let i3 ← «at» / width
    let i4 ← width + i3
    let i5 ← Slice.index_usize weights i4
    let i6 ← «at» + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := «at», «end» := i6 }
    let i7 ← range_keys.share.inner s weights
    let i8 ← mldsa.ring.mul i5 i7
    let total1 ← mldsa.ring.add total i8
    let at1 ← «at» + len
    ok (cont (total1, at1))
  else ok (done total)

/-- [freshet::prepare::values::score]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.score_loop
  (values : Slice Std.U32) (width : Std.Usize) (weights : Slice Std.U32)
  (total : Std.U32) («at» : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (total1, at1) => prepare.values.score_loop.body values width weights
      total1 at1)
    (total, «at»)

/-- [freshet::prepare::values::score]:
    Source: 'freshet/src/prepare/values.rs' -/
@[reducible]
def _root_.freshet.prepare.values.score
  (values : Slice Std.U32) (width : Std.Usize) (weights : Slice Std.U32) :
  Result Std.U32
  := do
  prepare.values.score_loop values width weights 0#u32 0#usize

/-- [freshet::prepare::values::weight_count]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.weight_count
  (len : Std.Usize) (width : Std.Usize) : Result Std.Usize := do
  let i ← len + width
  let i1 ← i - 1#usize
  let i2 ← i1 / width
  width + i2

/-- [freshet::prepare::values::masked_scores]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.masked_scores_loop.body
  (row : Slice Std.U32) (width : Std.Usize) (weights : Slice Std.U32)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← len + r
    let i1 ← Slice.index_usize row i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) row
        { «end» := len }
    let i2 ← prepare.values.weight_count len width
    let i3 ← i2 * r
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) weights
        { start := i3 }
    let i4 ← prepare.values.score s width s1
    let i5 ← mldsa.ring.add i1 i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [freshet::prepare::values::masked_scores]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.masked_scores_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (width : Std.Usize) (weights : Slice Std.U32) (out : alloc.vec.Vec Std.U32)
  (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.values.masked_scores_loop.body row width
      weights len iter1 out1)
    (iter, out)

/-- [freshet::prepare::values::masked_scores]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.masked_scores
  (row : Slice Std.U32) (width : Std.Usize) (repeats : Std.Usize)
  (weights : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len row
  let len ← i - repeats
  prepare.values.masked_scores_loop { start := 0#usize, «end» := repeats } row
    width weights out len

/-- [freshet::prepare::values::times_root]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.times_root_loop.body
  (x : Std.U32) (p : Slice Std.U32) (e : Std.Usize) :
  Result (ControlFlow ((Slice Std.U32) × Std.Usize) (Slice Std.U32))
  := do
  if e > 0#usize
  then
    let i ← e - 1#usize
    let i1 ← Slice.index_usize p i
    let i2 ← Slice.index_usize p e
    let i3 ← mldsa.ring.mul x i2
    let i4 ← mldsa.ring.sub i1 i3
    let s ← Slice.update p e i4
    let e1 ← e - 1#usize
    ok (cont (s, e1))
  else ok (done p)

/-- [freshet::prepare::values::times_root]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.times_root_loop
  (p : Slice Std.U32) (x : Std.U32) (e : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (p1, e1) => prepare.values.times_root_loop.body x p1 e1)
    (p, e)

/-- [freshet::prepare::values::times_root]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.times_root
  (p : Slice Std.U32) (x : Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len p
  let e ← i - 1#usize
  let p1 ← prepare.values.times_root_loop p x e
  let i1 ← Slice.index_usize p1 0#usize
  let i2 ← mldsa.ring.mul x i1
  let i3 ← mldsa.ring.sub 0#u32 i2
  Slice.update p1 0#usize i3

/-- [freshet::prepare::values::basis]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.basis_loop0.body
  (points : Slice Std.U32) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec Std.U32)
  (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, below))
  | some k =>
    if k != j
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut p)
      let i ← Slice.index_usize points k
      let s1 ← prepare.values.times_root s i
      let i1 ← Slice.index_usize points j
      let i2 ← Slice.index_usize points k
      let i3 ← mldsa.ring.sub i1 i2
      let below1 ← mldsa.ring.mul below i3
      let p1 := deref_mut_back s1
      ok (cont (iter1, p1, below1))
    else ok (cont (iter1, p, below))

/-- [freshet::prepare::values::basis]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.basis_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (j : Std.Usize) (p : alloc.vec.Vec Std.U32) (below : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, p1, below1) => prepare.values.basis_loop0.body points j iter1
      p1 below1)
    (iter, p, below)

/-- [freshet::prepare::values::basis]: loop body 1:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.basis_loop1.body
  (scale : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (p : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some e =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p e
    let i1 ← mldsa.ring.mul i scale
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) p
        e
    let p1 := index_mut_back i1
    ok (cont (iter1, p1))

/-- [freshet::prepare::values::basis]: loop 1:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.basis_loop1
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec Std.U32)
  (scale : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, p1) => prepare.values.basis_loop1.body scale iter1 p1)
    (iter, p)

/-- [freshet::prepare::values::basis]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.basis
  (points : Slice Std.U32) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let p ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) p
      0#usize
  let i1 := Slice.len points
  let p1 := index_mut_back 1#u32
  let (p2, below) ←
    prepare.values.basis_loop0 { start := 0#usize, «end» := i1 } points j p1
      1#u32
  let scale ← range_keys.share.inverse below
  let i2 := alloc.vec.Vec.len p2
  prepare.values.basis_loop1 { start := 0#usize, «end» := i2 } p2 scale

/-- [freshet::prepare::values::to_coefficients]: loop body 1:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.to_coefficients_loop0_loop0.body
  (j : Std.Usize) (p : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p e
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) out e
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        j
    let v1 := index_mut_back1 i
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [freshet::prepare::values::to_coefficients]: loop 1:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.to_coefficients_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (j : Std.Usize)
  (p : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => prepare.values.to_coefficients_loop0_loop0.body j p
      iter1 out1)
    (iter, out)

/-- [freshet::prepare::values::to_coefficients]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.to_coefficients_loop0.body
  (points : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let p ← prepare.values.basis points j
    let i := Slice.len points
    let out1 ←
      prepare.values.to_coefficients_loop0_loop0
        { start := 0#usize, «end» := i } out j p
    ok (cont (iter1, out1))

/-- [freshet::prepare::values::to_coefficients]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.to_coefficients_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => prepare.values.to_coefficients_loop0.body points
      iter1 out1)
    (iter, out)

/-- [freshet::prepare::values::to_coefficients]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.to_coefficients
  (points : Slice Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len points
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len points
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v i1
  let i2 := Slice.len points
  prepare.values.to_coefficients_loop0 { start := 0#usize, «end» := i2 } points
    out

/-- [freshet::prepare::values::add_scaled]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.add_scaled_loop.body
  (row : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Slice.index_usize sum k
    let i1 ← Slice.index_usize row k
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (UScalar.cast .U64 weight)
    let i4 ← lift (core.num.U64.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U64.wrapping_add i i4)
    let s ← Slice.update sum k i5
    ok (cont (iter1, s))

/-- [freshet::prepare::values::add_scaled]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (row : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => prepare.values.add_scaled_loop.body row weight iter1
      sum1)
    (iter, sum)

/-- [freshet::prepare::values::add_scaled]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.add_scaled
  (sum : Slice Std.U64) (row : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len sum
  prepare.values.add_scaled_loop { start := 0#usize, «end» := i } sum row
    weight

/-- [freshet::prepare::values::blend_of]: loop body 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.blend_of_loop0.body
  (rows : Slice (alloc.vec.Vec Std.U32)) (parties : Slice Std.U32)
  (weights : Slice Std.U32) («at» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let i ← Slice.index_usize parties j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v ← Slice.index_usize rows i2
    let i3 ← «at» + n
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := «at», «end» := i3 }
    let i4 ← Slice.index_usize weights j
    let s2 ← prepare.values.add_scaled s s1 i4
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1))

/-- [freshet::prepare::values::blend_of]: loop 0:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.blend_of_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (parties : Slice Std.U32)
  (weights : Slice Std.U32) («at» : Std.Usize) (n : Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => prepare.values.blend_of_loop0.body rows parties
      weights «at» n iter1 sum1)
    (iter, sum)

/-- [freshet::prepare::values::blend_of]: loop body 1:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.values.blend_of_loop1.body
  (sum : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sum k
    let i1 ← range_keys.share.reduce_wide i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [freshet::prepare::values::blend_of]: loop 1:
    Source: 'freshet/src/prepare/values.rs' -/
@[rust_loop]
def _root_.freshet.prepare.values.blend_of_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.values.blend_of_loop1.body sum iter1 out1)
    (iter, out)

/-- [freshet::prepare::values::blend_of]:
    Source: 'freshet/src/prepare/values.rs' -/
def _root_.freshet.prepare.values.blend_of
  (rows : Slice (alloc.vec.Vec Std.U32)) (parties : Slice Std.U32)
  (weights : Slice Std.U32) («at» : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 n
  let i := Slice.len parties
  let sum1 ←
    prepare.values.blend_of_loop0 { start := 0#usize, «end» := i } rows parties
      weights «at» n sum
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  let out1 ←
    prepare.values.blend_of_loop1 { start := 0#usize, «end» := n } sum1 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) sum1
  ok out1

end freshet
