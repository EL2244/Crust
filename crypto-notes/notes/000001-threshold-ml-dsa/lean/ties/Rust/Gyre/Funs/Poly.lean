-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::poly::weights]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.weights_loop0_loop0.body
  (points : Slice Std.U32) («at» : Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some j =>
    if j != i
    then
      let i1 ← Slice.index_usize points j
      let i2 ← mldsa.ring.sub «at» i1
      let above1 ← mldsa.ring.mul above i2
      let i3 ← Slice.index_usize points i
      let i4 ← Slice.index_usize points j
      let i5 ← mldsa.ring.sub i3 i4
      let below1 ← mldsa.ring.mul below i5
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [gyre::poly::weights]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  («at» : Std.U32) (i : Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => poly.weights_loop0_loop0.body points «at» i
      iter1 above1 below1)
    (iter, above, below)

/-- [gyre::poly::weights]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.weights_loop0.body
  (points : Slice Std.U32) («at» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len points
    let (above, below) ←
      poly.weights_loop0_loop0 { start := 0#usize, «end» := i1 } points «at» i
        1#u32 1#u32
    let i2 ← field.inverse below
    let i3 ← mldsa.ring.mul above i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [gyre::poly::weights]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  («at» : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => poly.weights_loop0.body points «at» iter1 out1)
    (iter, out)

/-- [gyre::poly::weights]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.weights
  (points : Slice Std.U32) («at» : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len points
  poly.weights_loop0 { start := 0#usize, «end» := i1 } points «at» out

/-- [gyre::poly::combine]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.combine_loop0_loop0.body
  (w : Std.U64) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sum c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (core.num.U64.wrapping_mul w i2)
    let i4 ← lift (core.num.U64.wrapping_add i i3)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        sum c
    let sum1 := index_mut_back i4
    ok (cont (iter1, sum1))

/-- [gyre::poly::combine]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.combine_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (w : Std.U64) (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => poly.combine_loop0_loop0.body w v iter1 sum1)
    (iter, sum)

/-- [gyre::poly::combine]: loop body 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.combine_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sum c
    let i1 ← mldsa.ring.reduce i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        sum c
    let i2 ← lift (UScalar.cast .U64 i1)
    let sum1 := index_mut_back i2
    ok (cont (iter1, sum1))

/-- [gyre::poly::combine]: loop 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.combine_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => poly.combine_loop0_loop1.body iter1 sum1)
    (iter, sum)

/-- [gyre::poly::combine]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.combine_loop0.body
  (weights : Slice Std.U32) (vectors : Slice field.Shares) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize weights i
    let w ← lift (UScalar.cast .U64 i1)
    let s ← Slice.index_usize vectors i
    let sum1 ←
      poly.combine_loop0_loop0 { start := 0#usize, «end» := len } sum w s
    let i2 ← i % 32#usize
    if i2 = 31#usize
    then
      let sum2 ←
        poly.combine_loop0_loop1 { start := 0#usize, «end» := len } sum1
      ok (cont (iter1, sum2))
    else ok (cont (iter1, sum1))

/-- [gyre::poly::combine]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.combine_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U32)
  (vectors : Slice field.Shares) (len : Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => poly.combine_loop0.body weights vectors len iter1
      sum1)
    (iter, sum)

/-- [gyre::poly::combine]: loop body 3:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.combine_loop1.body
  (sum : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sum c
    let i1 ← mldsa.ring.reduce i
    let v ← alloc.vec.Vec.push out i1
    ok (cont (iter1, v))

/-- [gyre::poly::combine]: loop 3:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.combine_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => poly.combine_loop1.body sum iter1 out1)
    (iter, out)

/-- [gyre::poly::combine]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.combine
  (weights : Slice Std.U32) (vectors : Slice field.Shares) (len : Std.Usize) :
  Result field.Shares
  := do
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 len
  let i := Slice.len weights
  let sum1 ←
    poly.combine_loop0 { start := 0#usize, «end» := i } weights vectors len sum
  let out ← field.Shares.with_room len
  let out1 ← poly.combine_loop1 { start := 0#usize, «end» := len } sum1 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) sum1
  ok out1

/-- [gyre::poly::syndrome]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.syndrome_loop0_loop0.body
  (vectors : Slice field.Shares) (c : Std.Usize) (w : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w j
    let s ← Slice.index_usize vectors j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s c
    let i2 ← mldsa.ring.mul i i1
    let gap1 ← mldsa.ring.sub gap i2
    ok (cont (iter1, gap1))

/-- [gyre::poly::syndrome]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.syndrome_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (vectors : Slice field.Shares)
  (c : Std.Usize) (w : alloc.vec.Vec Std.U32) (gap : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, gap1) => poly.syndrome_loop0_loop0.body vectors c w iter1
      gap1)
    (iter, gap)

/-- [gyre::poly::syndrome]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.syndrome_loop0.body
  (points : Slice Std.U32) (vectors : Slice field.Shares) (f : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← f + 1#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) points
        { «end» := i1 }
    let i2 ← Slice.index_usize points i
    let w ← poly.weights s i2
    let s1 ← Slice.index_usize vectors i
    let gap ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s1 c
    let i3 ← f + 1#usize
    let gap1 ←
      poly.syndrome_loop0_loop0 { start := 0#usize, «end» := i3 } vectors c w
        gap
    let i4 ← ct.open core.marker.CopyU32 gap1
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [gyre::poly::syndrome]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.syndrome_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (vectors : Slice field.Shares) (f : Std.Usize) (c : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => poly.syndrome_loop0.body points vectors f c iter1
      out1)
    (iter, out)

/-- [gyre::poly::syndrome]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.syndrome
  (points : Slice Std.U32) (vectors : Slice field.Shares) (f : Std.Usize)
  (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  poly.syndrome_loop0 { start := 0#usize, «end» := i } points vectors f c
    (alloc.vec.Vec.new Std.U32)

/-- [gyre::poly::mismatch]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.mismatch_loop0_loop0.body
  (vectors : Slice field.Shares) (len : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize)
  (expected : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    field.Shares) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some c =>
    if found = len
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          expected c
      let s ← Slice.index_usize vectors i
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s c
      let b ← ct.open core.core.marker.CopyBool (i1 != i2)
      if b
      then ok (cont (iter1, c, expected))
      else ok (cont (iter1, found, expected))
    else ok (cont (iter1, found, expected))

/-- [gyre::poly::mismatch]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.mismatch_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (vectors : Slice field.Shares)
  (len : Std.Usize) (found : Std.Usize) (i : Std.Usize)
  (expected : field.Shares) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1, expected1) => poly.mismatch_loop0_loop0.body vectors
      len i iter1 found1 expected1)
    (iter, found, expected)

/-- [gyre::poly::mismatch]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.mismatch_loop0.body
  (points : Slice Std.U32) (vectors : Slice field.Shares) (f : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (found : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    if found = len
    then
      let i1 ← f + 1#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) points
          { «end» := i1 }
      let i2 ← Slice.index_usize points i
      let v ← poly.weights s i2
      let s1 := alloc.vec.Vec.deref v
      let expected ← poly.combine s1 vectors len
      let found1 ←
        poly.mismatch_loop0_loop0 { start := 0#usize, «end» := len } vectors
          len found i expected
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [gyre::poly::mismatch]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.mismatch_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (vectors : Slice field.Shares) (f : Std.Usize) (len : Std.Usize)
  (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => poly.mismatch_loop0.body points vectors f len iter1
      found1)
    (iter, found)

/-- [gyre::poly::mismatch]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.mismatch
  (points : Slice Std.U32) (vectors : Slice field.Shares) (f : Std.Usize)
  (len : Std.Usize) :
  Result Std.Usize
  := do
  let i ← f + 1#usize
  let i1 := Slice.len points
  poly.mismatch_loop0 { start := i, «end» := i1 } points vectors f len len

/-- [gyre::poly::eliminate]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.eliminate_loop0.body
  (width : Std.Usize) (r : Std.Usize) (scale : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let i ← r * width
    let i1 ← i + k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) rows
        i1
    let i3 ← mldsa.ring.mul i2 scale
    let i4 ← r * width
    let i5 ← i4 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        rows i5
    let rows1 := index_mut_back i3
    ok (cont (iter1, rows1))

/-- [gyre::poly::eliminate]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.eliminate_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (width : Std.Usize) (r : Std.Usize) (scale : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rows1) => poly.eliminate_loop0.body width r scale iter1 rows1)
    (iter, rows)

/-- [gyre::poly::eliminate]: loop body 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.eliminate_loop1_loop0.body
  (width : Std.Usize) (r : Std.Usize) (i : Std.Usize) (factor : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let i1 ← i * width
    let i2 ← i1 + k
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) rows
        i2
    let i4 ← r * width
    let i5 ← i4 + k
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) rows
        i5
    let i7 ← mldsa.ring.mul factor i6
    let i8 ← mldsa.ring.sub i3 i7
    let i9 ← i * width
    let i10 ← i9 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        rows i10
    let rows1 := index_mut_back i8
    ok (cont (iter1, rows1))

/-- [gyre::poly::eliminate]: loop 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.eliminate_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (width : Std.Usize) (r : Std.Usize) (i : Std.Usize) (factor : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rows1) => poly.eliminate_loop1_loop0.body width r i factor
      iter1 rows1)
    (iter, rows)

/-- [gyre::poly::eliminate]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.eliminate_loop1.body
  (width : Std.Usize) (r : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let i1 ← i * width
    let i2 ← i1 + c
    let factor ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) rows
        i2
    if i != r
    then
      if factor != 0#u32
      then
        let rows1 ←
          poly.eliminate_loop1_loop0 { start := 0#usize, «end» := width } rows
            width r i factor
        ok (cont (iter1, rows1))
      else ok (cont (iter1, rows))
    else ok (cont (iter1, rows))

/-- [gyre::poly::eliminate]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.eliminate_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (width : Std.Usize) (r : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rows1) => poly.eliminate_loop1.body width r c iter1 rows1)
    (iter, rows)

/-- [gyre::poly::eliminate]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.eliminate
  (rows : alloc.vec.Vec Std.U32) (width : Std.Usize) (r : Std.Usize)
  (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← r * width
  let i1 ← i + c
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) rows i1
  let scale ← field.inverse i2
  let rows1 ←
    poly.eliminate_loop0 { start := 0#usize, «end» := width } rows width r
      scale
  let i3 := alloc.vec.Vec.len rows1
  let i4 ← i3 / width
  poly.eliminate_loop1 { start := 0#usize, «end» := i4 } rows1 width r c

/-- [gyre::poly::solve]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.solve_loop0_loop0.body
  (rows : alloc.vec.Vec Std.U32) (width : Std.Usize) (count : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    if found = count
    then
      let i1 ← i * width
      let i2 ← i1 + c
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          rows i2
      if i3 != 0#u32
      then ok (cont (iter1, i))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [gyre::poly::solve]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.solve_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (width : Std.Usize) (count : Std.Usize) (c : Std.Usize) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => poly.solve_loop0_loop0.body rows width count c
      iter1 found1)
    (iter, found)

/-- [gyre::poly::solve]: loop body 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.solve_loop0_loop1.body
  (width : Std.Usize) (used : Std.Usize) (found : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let i ← used * width
    let i1 ← i + k
    let i2 ← found * width
    let i3 ← i2 + k
    let s1 ← core.slice.Slice.swap s i1 i3
    let rows1 := deref_mut_back s1
    ok (cont (iter1, rows1))

/-- [gyre::poly::solve]: loop 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.solve_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (width : Std.Usize) (used : Std.Usize) (found : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rows1) => poly.solve_loop0_loop1.body width used found iter1
      rows1)
    (iter, rows)

/-- [gyre::poly::solve]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.solve_loop0.body
  (width : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (pivots : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, pivots))
  | some c =>
    let used := alloc.vec.Vec.len pivots
    let found ←
      poly.solve_loop0_loop0 { start := used, «end» := count } rows width count
        c count
    if found < count
    then
      let rows1 ←
        poly.solve_loop0_loop1 { start := 0#usize, «end» := width } rows width
          used found
      let rows2 ← poly.eliminate rows1 width used c
      let pivots1 ← alloc.vec.Vec.push pivots c
      ok (cont (iter1, rows2, pivots1))
    else ok (cont (iter1, rows, pivots))

/-- [gyre::poly::solve]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.solve_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (width : Std.Usize) (count : Std.Usize) (pivots : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, rows1, pivots1) => poly.solve_loop0.body width count iter1
      rows1 pivots1)
    (iter, rows, pivots)

/-- [gyre::poly::solve]: loop body 3:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.solve_loop1.body
  (rows : alloc.vec.Vec Std.U32) (unknowns : Std.Usize) (width : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (solution : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done solution)
  | some r =>
    let i ← r * width
    let i1 ← i + unknowns
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) rows
        i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pivots r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        solution i3
    let solution1 := index_mut_back i2
    ok (cont (iter1, solution1))

/-- [gyre::poly::solve]: loop 3:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.solve_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (unknowns : Std.Usize) (width : Std.Usize) (solution : alloc.vec.Vec Std.U32)
  (pivots : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, solution1) => poly.solve_loop1.body rows unknowns width pivots
      iter1 solution1)
    (iter, solution)

/-- [gyre::poly::solve]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.solve
  (rows : alloc.vec.Vec Std.U32) (unknowns : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let width ← unknowns + 1#usize
  let i := alloc.vec.Vec.len rows
  let count ← i / width
  let solution ← alloc.vec.from_elem core.clone.CloneU32 0#u32 unknowns
  let (rows1, pivots) ←
    poly.solve_loop0 { start := 0#usize, «end» := unknowns } rows width count
      (alloc.vec.Vec.new Std.Usize)
  let i1 := alloc.vec.Vec.len pivots
  poly.solve_loop1 { start := 0#usize, «end» := i1 } rows1 unknowns width
    solution pivots

/-- [gyre::poly::evaluate]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.evaluate_loop.body
  (coefficients : Slice Std.U32) (x : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (value : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some j =>
    let i ← mldsa.ring.mul value x
    let i1 := Slice.len coefficients
    let i2 ← i1 - 1#usize
    let i3 ← i2 - j
    let i4 ← Slice.index_usize coefficients i3
    let value1 ← mldsa.ring.add i i4
    ok (cont (iter1, value1))

/-- [gyre::poly::evaluate]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.evaluate_loop
  (iter : core.ops.range.Range Std.Usize) (coefficients : Slice Std.U32)
  (x : Std.U32) (value : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, value1) => poly.evaluate_loop.body coefficients x iter1
      value1)
    (iter, value)

/-- [gyre::poly::evaluate]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.evaluate
  (coefficients : Slice Std.U32) (x : Std.U32) : Result Std.U32 := do
  let i := Slice.len coefficients
  poly.evaluate_loop { start := 0#usize, «end» := i } coefficients x 0#u32

/-- [gyre::poly::suspects]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.suspects_loop0_loop0.body
  (points : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (power : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some _ =>
    let rows1 ← alloc.vec.Vec.push rows power
    let i1 ← Slice.index_usize points i
    let power1 ← mldsa.ring.mul power i1
    ok (cont (iter1, rows1, power1))

/-- [gyre::poly::suspects]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.suspects_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (rows : alloc.vec.Vec Std.U32) (i : Std.Usize) (power : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rows1, power1) => poly.suspects_loop0_loop0.body points i
      iter1 rows1 power1)
    (iter, rows, power)

/-- [gyre::poly::suspects]: loop body 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.suspects_loop0_loop1.body
  (points : Slice Std.U32) (values : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (power : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, power))
  | some _ =>
    let i1 ← Slice.index_usize values i
    let i2 ← mldsa.ring.mul i1 power
    let i3 ← mldsa.ring.sub 0#u32 i2
    let rows1 ← alloc.vec.Vec.push rows i3
    let i4 ← Slice.index_usize points i
    let power1 ← mldsa.ring.mul power i4
    ok (cont (iter1, rows1, power1))

/-- [gyre::poly::suspects]: loop 2:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.suspects_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (values : Slice Std.U32) (rows : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (power : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, rows1, power1) => poly.suspects_loop0_loop1.body points values
      i iter1 rows1 power1)
    (iter, rows, power)

/-- [gyre::poly::suspects]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.suspects_loop0.body
  (points : Slice Std.U32) (values : Slice Std.U32) (f : Std.Usize)
  (e : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let i1 ← e + f
    let i2 ← i1 + 1#usize
    let rows1 ←
      poly.suspects_loop0_loop0 { start := 0#usize, «end» := i2 } points rows i
        1#u32
    let (rows2, power) ←
      poly.suspects_loop0_loop1 { start := 0#usize, «end» := e } points values
        rows1 i 1#u32
    let i3 ← Slice.index_usize values i
    let i4 ← mldsa.ring.mul i3 power
    let rows3 ← alloc.vec.Vec.push rows2 i4
    ok (cont (iter1, rows3))

/-- [gyre::poly::suspects]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.suspects_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (values : Slice Std.U32) (f : Std.Usize) (e : Std.Usize)
  (rows : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rows1) => poly.suspects_loop0.body points values f e iter1
      rows1)
    (iter, rows)

/-- [gyre::poly::suspects]: loop body 3:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.suspects_loop1.body
  (points : Slice Std.U32) (values : Slice Std.U32) (f : Std.Usize)
  (locator : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (xs : alloc.vec.Vec Std.U32) (ys : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some i =>
    let i1 := alloc.vec.Vec.len xs
    if i1 <= f
    then
      let s := alloc.vec.Vec.deref locator
      let i2 ← Slice.index_usize points i
      let i3 ← poly.evaluate s i2
      if i3 != 0#u32
      then
        let i4 ← Slice.index_usize points i
        let xs1 ← alloc.vec.Vec.push xs i4
        let i5 ← Slice.index_usize values i
        let ys1 ← alloc.vec.Vec.push ys i5
        ok (cont (iter1, xs1, ys1))
      else ok (cont (iter1, xs, ys))
    else ok (cont (iter1, xs, ys))

/-- [gyre::poly::suspects]: loop 3:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.suspects_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (values : Slice Std.U32) (f : Std.Usize) (locator : alloc.vec.Vec Std.U32)
  (xs : alloc.vec.Vec Std.U32) (ys : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, xs1, ys1) => poly.suspects_loop1.body points values f locator
      iter1 xs1 ys1)
    (iter, xs, ys)

/-- [gyre::poly::suspects]: loop body 5:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.suspects_loop2_loop0.body
  (ys : alloc.vec.Vec Std.U32) (w : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (expected : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expected)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) ys j
    let i2 ← mldsa.ring.mul i i1
    let expected1 ← mldsa.ring.add expected i2
    ok (cont (iter1, expected1))

/-- [gyre::poly::suspects]: loop 5:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.suspects_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (ys : alloc.vec.Vec Std.U32)
  (w : alloc.vec.Vec Std.U32) (expected : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, expected1) => poly.suspects_loop2_loop0.body ys w iter1
      expected1)
    (iter, expected)

/-- [gyre::poly::suspects]: loop body 4:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.suspects_loop2.body
  (points : Slice Std.U32) (values : Slice Std.U32)
  (xs : alloc.vec.Vec Std.U32) (ys : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref xs
    let i1 ← Slice.index_usize points i
    let w ← poly.weights s i1
    let i2 := alloc.vec.Vec.len xs
    let expected ←
      poly.suspects_loop2_loop0 { start := 0#usize, «end» := i2 } ys w 0#u32
    let i3 ← Slice.index_usize values i
    let out1 ← alloc.vec.Vec.push out (expected != i3)
    ok (cont (iter1, out1))

/-- [gyre::poly::suspects]: loop 4:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.suspects_loop2
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (values : Slice Std.U32) (xs : alloc.vec.Vec Std.U32)
  (ys : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => poly.suspects_loop2.body points values xs ys iter1
      out1)
    (iter, out)

/-- [gyre::poly::suspects]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.suspects
  (points : Slice Std.U32) (values : Slice Std.U32) (f : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  let i := Slice.len points
  let i1 ← i - f
  let i2 ← i1 - 1#usize
  let e ← i2 / 2#usize
  let i3 := Slice.len points
  let rows ←
    poly.suspects_loop0 { start := 0#usize, «end» := i3 } points values f e
      (alloc.vec.Vec.new Std.U32)
  let i4 ← 2#usize * e
  let i5 ← i4 + f
  let i6 ← i5 + 1#usize
  let v ← poly.solve rows i6
  let i7 ← e + f
  let i8 ← i7 + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) v { start := i8 }
  let locator ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let locator1 ← alloc.vec.Vec.push locator 1#u32
  let i9 := Slice.len points
  let (xs, ys) ←
    poly.suspects_loop1 { start := 0#usize, «end» := i9 } points values f
      locator1 (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U32)
  let i10 := Slice.len points
  poly.suspects_loop2 { start := 0#usize, «end» := i10 } points values xs ys
    (alloc.vec.Vec.new Bool)

/-- [gyre::poly::decode]: loop body 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.decode_loop0_loop0.body
  (points : alloc.vec.Vec Std.U32) (vectors : alloc.vec.Vec field.Shares)
  (bad : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (xs : alloc.vec.Vec Std.U32) (vs : alloc.vec.Vec field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec field.Shares)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec field.Shares)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, vs))
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) bad i
    if b
    then ok (cont (iter1, xs, vs))
    else
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          points i
      let xs1 ← alloc.vec.Vec.push xs i1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          field.Shares) vectors i
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 s
      let vs1 ← alloc.vec.Vec.push vs v
      ok (cont (iter1, xs1, vs1))

/-- [gyre::poly::decode]: loop 1:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.decode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32)
  (vectors : alloc.vec.Vec field.Shares) (bad : alloc.vec.Vec Bool)
  (xs : alloc.vec.Vec Std.U32) (vs : alloc.vec.Vec field.Shares) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares))
  := do
  loop
    (fun (iter1, xs1, vs1) => poly.decode_loop0_loop0.body points vectors bad
      iter1 xs1 vs1)
    (iter, xs, vs)

/-- [gyre::poly::decode]: loop body 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop_body]
def _root_.gyre.poly.decode_loop0.body
  (f : Std.Usize) (len : Std.Usize) (points : alloc.vec.Vec Std.U32)
  (vectors : alloc.vec.Vec field.Shares) (settled : Bool) (stuck : Bool) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares) ×
    Bool × Bool) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares) ×
    Bool))
  := do
  if settled
  then ok (done (points, vectors, true))
  else
    if stuck
    then ok (done (points, vectors, false))
    else
      let i := alloc.vec.Vec.len points
      let i1 ← 2#usize * f
      if i > i1
      then
        let s := alloc.vec.Vec.deref points
        let s1 := alloc.vec.Vec.deref vectors
        let c ← poly.mismatch s s1 f len
        if c = len
        then ok (cont (points, vectors, true, false))
        else
          let s2 := alloc.vec.Vec.deref points
          let s3 := alloc.vec.Vec.deref points
          let s4 := alloc.vec.Vec.deref vectors
          let v ← poly.syndrome s3 s4 f c
          let s5 := alloc.vec.Vec.deref v
          let bad ← poly.suspects s2 s5 f
          let i2 := alloc.vec.Vec.len points
          let (xs, vs) ←
            poly.decode_loop0_loop0 { start := 0#usize, «end» := i2 } points
              vectors bad (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new
              field.Shares)
          let i3 := alloc.vec.Vec.len xs
          let i4 := alloc.vec.Vec.len points
          ok (cont (xs, vs, false, i3 = i4))
      else ok (done (points, vectors, false))

/-- [gyre::poly::decode]: loop 0:
    Source: 'gyre/src/poly.rs' -/
@[rust_loop]
def _root_.gyre.poly.decode_loop0
  (f : Std.Usize) (len : Std.Usize) (points : alloc.vec.Vec Std.U32)
  (vectors : alloc.vec.Vec field.Shares) (settled : Bool) (stuck : Bool) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares) × Bool)
  := do
  loop
    (fun (points1, vectors1, settled1, stuck1) => poly.decode_loop0.body f len
      points1 vectors1 settled1 stuck1)
    (points, vectors, settled, stuck)

/-- [gyre::poly::decode]:
    Source: 'gyre/src/poly.rs' -/
def _root_.gyre.poly.decode
  (points : alloc.vec.Vec Std.U32) (vectors : alloc.vec.Vec field.Shares)
  (f : Std.Usize) (len : Std.Usize) :
  Result (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares)))
  := do
  let (points1, vectors1, settled) ←
    poly.decode_loop0 f len points vectors false false
  if settled
  then ok (some (points1, vectors1))
  else ok none

end gyre
