-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::capped::cholesky::inner]: loop body 0:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.cholesky.inner_loop.body
  (a : Slice Std.I32) (b : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Slice.index_usize a l
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← Slice.index_usize b l
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let i4 ← lift (core.num.I64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.I64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [rime_earned::capped::cholesky::inner]: loop 0:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.cholesky.inner_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I32)
  (b : Slice Std.I32) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => capped.cholesky.inner_loop.body a b iter1 sum1)
    (iter, sum)

/-- [rime_earned::capped::cholesky::inner]:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
def _root_.rime_earned.capped.cholesky.inner
  (a : Slice Std.I32) (b : Slice Std.I32) : Result Std.I64 := do
  let i := Slice.len a
  capped.cholesky.inner_loop { start := 0#usize, «end» := i } a b 0#i64

/-- [rime_earned::capped::cholesky::next_row]: loop body 0:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.cholesky.next_row_loop.body
  (a : Slice Std.I64) (i : Std.Usize) (n : Std.Usize) (above : Slice Std.I32)
  (row : Slice Std.I32) (norm : Std.I64) (fine : Bool) (j : Std.Usize) :
  Result (ControlFlow ((Slice Std.I32) × Std.I64 × Bool × Std.Usize) ((Slice
    Std.I32) × Std.I64 × Bool))
  := do
  if fine
  then
    if j < i
    then
      let i1 ← Slice.index_usize a j
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.I32) row
          { «end» := j }
      let i2 ← n * j
      let i3 ← n * j
      let i4 ← i3 + j
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.I32) above
          { start := i2, «end» := i4 }
      let i5 ← capped.cholesky.inner s s1
      let i6 ← i1 - i5
      let i7 ← n * j
      let i8 ← i7 + j
      let i9 ← Slice.index_usize above i8
      let i10 ← lift (core.convert.num.FromI64I32.from i9)
      let v ← i6 / i10
      let i11 ← core.num.I64.unsigned_abs v
      let i12 ← 1#u64 <<< 30#i32
      let (row1, norm1, fine1) ←
        if i11 <= i12
        then
          do
          let i13 ← lift (IScalar.cast .I32 v)
          let s2 ← Slice.update row j i13
          let i14 ← v * v
          let norm2 ← norm + i14
          let i15 ← 1#i64 <<< 60#i32
          ok (s2, norm2, decide (norm2 <= i15))
        else ok (row, norm, false)
      let j1 ← j + 1#usize
      ok (cont (row1, norm1, fine1, j1))
    else ok (done (row, norm, true))
  else ok (done (row, norm, false))

/-- [rime_earned::capped::cholesky::next_row]: loop 0:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.cholesky.next_row_loop
  (a : Slice Std.I64) (i : Std.Usize) (n : Std.Usize) (above : Slice Std.I32)
  (row : Slice Std.I32) (norm : Std.I64) (fine : Bool) (j : Std.Usize) :
  Result ((Slice Std.I32) × Std.I64 × Bool)
  := do
  loop
    (fun (row1, norm1, fine1, j1) => capped.cholesky.next_row_loop.body a i n
      above row1 norm1 fine1 j1)
    (row, norm, fine, j)

/-- [rime_earned::capped::cholesky::next_row]:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
def _root_.rime_earned.capped.cholesky.next_row
  (a : Slice Std.I64) (i : Std.Usize) (n : Std.Usize) (above : Slice Std.I32)
  (row : Slice Std.I32) :
  Result (Bool × (Slice Std.I32))
  := do
  let (row1, norm, fine) ←
    capped.cholesky.next_row_loop a i n above row 0#i64 true 0#usize
  if fine
  then
    let i1 ← Slice.index_usize a i
    let i2 ← i1 - norm
    let i3 ← 1#i64 <<< 40#i32
    if i2 >= i3
    then
      let i4 ← Slice.index_usize a i
      let i5 ← i4 - norm
      let i6 ← lift (IScalar.hcast .U64 i5)
      let i7 ← core.num.U64.isqrt i6
      let i8 ← lift (UScalar.hcast .I32 i7)
      let row2 ← Slice.update row1 i i8
      ok (true, row2)
    else ok (false, row1)
  else ok (false, row1)

/-- [rime_earned::capped::cholesky::factor]: loop body 0:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.cholesky.factor_loop.body
  (a : Slice Std.I64) (n : Std.Usize) (l : alloc.vec.Vec Std.I32)
  (diagonal : alloc.vec.Vec Std.U64) (row : alloc.vec.Vec Std.I32)
  (fine : Bool) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.I32) × (alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.I32) × Bool × Std.Usize) ((alloc.vec.Vec Std.U64) ×
    Bool))
  := do
  if fine
  then
    if i < n
    then
      let i1 ← n * i
      let i2 ← i + 1#usize
      let i3 ← n * i2
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) a
          { start := i1, «end» := i3 }
      let s1 := alloc.vec.Vec.deref l
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
      let (fine1, s3) ← capped.cholesky.next_row s i n s1 s2
      let i4 ← n * i
      let i5 ← i + 1#usize
      let i6 ← n * i5
      let (s4, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.I32) l { start := i4, «end» := i6 }
      let row1 := deref_mut_back s3
      let s5 := alloc.vec.Vec.deref row1
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyI32 s4 s5
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
          row1 i
      let i8 ← lift (IScalar.hcast .U64 i7)
      let diagonal1 ← alloc.vec.Vec.push diagonal i8
      let i9 ← i + 1#usize
      let l1 := index_mut_back s6
      ok (cont (l1, diagonal1, row1, fine1, i9))
    else ok (done (diagonal, true))
  else ok (done (diagonal, false))

/-- [rime_earned::capped::cholesky::factor]: loop 0:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.cholesky.factor_loop
  (a : Slice Std.I64) (n : Std.Usize) (l : alloc.vec.Vec Std.I32)
  (diagonal : alloc.vec.Vec Std.U64) (row : alloc.vec.Vec Std.I32)
  (fine : Bool) (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (l1, diagonal1, row1, fine1, i1) => capped.cholesky.factor_loop.body a
      n l1 diagonal1 row1 fine1 i1)
    (l, diagonal, row, fine, i)

/-- [rime_earned::capped::cholesky::factor]:
    Source: 'rime-earned/src/capped/cholesky.rs' -/
def _root_.rime_earned.capped.cholesky.factor
  (a : Slice Std.I64) (n : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U64))
  := do
  let i ← n * n
  let l ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i
  let diagonal := alloc.vec.Vec.with_capacity Std.U64 n
  let row ← alloc.vec.from_elem core.clone.CloneI32 0#i32 n
  let (diagonal1, fine) ←
    capped.cholesky.factor_loop a n l diagonal row true 0#usize
  if fine
  then ok (some diagonal1)
  else ok none

end rime_earned
