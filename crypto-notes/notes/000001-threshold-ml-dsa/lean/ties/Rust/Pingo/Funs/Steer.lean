-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Stream
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::steer::Q]
    Source: 'glaze/shared/src/steer.rs' -/
@[global_simps, irreducible]
def _root_.pingo.steer.Q : Result Std.U64 := ok (UScalar.cast .U64 mldsa.ring.Q)

/-- [pingo::steer::GAMMA2]
    Source: 'glaze/shared/src/steer.rs' -/
@[global_simps, irreducible]
def _root_.pingo.steer.GAMMA2 : Result Std.I64 := do
  let i ← steer.Q
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 - 1#i64
  i2 / 32#i64

/-- [pingo::steer::moved_row]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.moved_row_loop.body
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (k : Std.Usize)
  (choice : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (moved : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done moved)
  | some n =>
    let (_, row, _) ← Array.index_usize near n
    let (_, _, i) ← Array.index_usize near n
    if row = k
    then
      let i1 ← choice >>> n
      let i2 ← lift (i1 &&& 1#usize)
      if i2 = 1#usize
      then
        let i3 ← Array.index_usize moved i
        let i4 ←
          if i3 >= 0#i32
          then
            do
            let i5 ← steer.GAMMA2
            let i6 ← lift (IScalar.cast .I32 i5)
            2#i32 * i6
          else
            do
            let i5 ← steer.GAMMA2
            let i6 ← lift (IScalar.cast .I32 i5)
            (-2)#i32 * i6
        let i5 ← Array.index_usize moved i
        let i6 ← i5 - i4
        let a ← Array.update moved i i6
        ok (cont (iter1, a))
      else ok (cont (iter1, moved))
    else ok (cont (iter1, moved))

/-- [pingo::steer::moved_row]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.moved_row_loop
  (iter : core.ops.range.Range Std.Usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (k : Std.Usize)
  (choice : Std.Usize) (moved : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, moved1) => steer.moved_row_loop.body near k choice iter1
      moved1)
    (iter, moved)

/-- [pingo::steer::moved_row]:
    Source: 'glaze/shared/src/steer.rs' -/
@[reducible]
def _root_.pingo.steer.moved_row
  (low : Array Std.I32 256#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (k : Std.Usize)
  (choice : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  steer.moved_row_loop { start := 0#usize, «end» := 6#usize } near k choice low

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop body 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.hints_loop0_loop0_loop0.body
  (row : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.I32 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    64#usize)) (Array Std.I32 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← Slice.index_usize row i
    let i3 ← lift (core.num.I32.wrapping_add i1 i2)
    let a ← Array.update x i i3
    ok (cont (iter1, a))

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.hints_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 64#usize)
  (row : Slice Std.I32) :
  Result (Array Std.I32 64#usize)
  := do
  loop
    (fun (iter1, x1) => steer.Table.hints_loop0_loop0_loop0.body row iter1 x1)
    (iter, x)

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.hints_loop0_loop0.body
  (self : steer.Table) (k : Std.Usize) (places : Slice Std.Usize)
  (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.I32 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    64#usize)) (steer.Table × (Array Std.I32 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        768#usize)) self.low k
    let i ← Slice.index_usize places j
    let i1 ← 64#usize * part
    let i2 ← i + i1
    let i3 ← Slice.index_usize places j
    let i4 ← 64#usize * part
    let i5 ← i3 + i4
    let i6 ← i5 + 64#usize
    let row ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) a
        { start := i2, «end» := i6 }
    let x1 ←
      steer.Table.hints_loop0_loop0_loop0
        { start := 0#usize, «end» := 64#usize } x row
    ok (cont (iter1, x1))

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.hints_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table) (k : Std.Usize)
  (places : Slice Std.Usize) (part : Std.Usize) (x : Array Std.I32 64#usize) :
  Result (steer.Table × (Array Std.I32 64#usize))
  := do
  loop
    (fun (iter1, x1) => steer.Table.hints_loop0_loop0.body self k places part
      iter1 x1)
    (iter, x)

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop body 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.hints_loop0_loop1.body
  (self : steer.Table) (x : Array Std.I32 64#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.I64)
    (steer.Table × Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum, «over»))
  | some i =>
    let i1 ← steer.GAMMA2
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← Array.index_usize x i
    let i4 ← core.num.I32.wrapping_abs i3
    let g ← lift (core.num.I32.wrapping_sub i2 i4)
    let i5 ← core.num.I32.wrapping_abs g
    let i6 ← lift (core.num.I32.wrapping_sub self.reach i5)
    let y ← core.cmp.Ord.max.trait_default core.cmp.OrdI32 i6 0#i32
    let past ← g >>> 31#i32
    let i7 ← lift (IScalar.cast .I64 y)
    let i8 ← lift (y ^^^ past)
    let i9 ← lift (core.num.I32.wrapping_sub i8 past)
    let i10 ← lift (IScalar.cast .I64 i9)
    let i11 ← lift (core.num.I64.wrapping_mul i7 i10)
    let sum1 ← lift (core.num.I64.wrapping_add sum i11)
    let i12 ← lift (IScalar.cast .I64 past)
    let over1 ← lift (core.num.I64.wrapping_sub «over» i12)
    ok (cont (iter1, sum1, over1))

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.hints_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table) (sum : Std.I64)
  («over» : Std.I64) (x : Array Std.I32 64#usize) :
  Result (steer.Table × Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, sum1, over1) => steer.Table.hints_loop0_loop1.body self x
      iter1 sum1 over1)
    (iter, sum, «over»)

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.hints_loop0.body
  (k : Std.Usize) (places : Slice Std.Usize) (low : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table) (sum : Std.I64)
  («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × Std.I64
    × Std.I64) (steer.Table × Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum, «over»))
  | some part =>
    let x := Array.repeat 64#usize 0#i32
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x)
    let i ← 64#usize * part
    let i1 ← 64#usize * part
    let i2 ← i1 + 64#usize
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) low
        { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI32 s s1
    let i3 := Slice.len places
    let x1 := to_slice_mut_back s2
    let (self1, x2) ←
      steer.Table.hints_loop0_loop0 { start := 0#usize, «end» := i3 } self k
        places part x1
    let (self2, sum1, over1) ←
      steer.Table.hints_loop0_loop1 { start := 0#usize, «end» := 64#usize }
        self1 sum «over» x2
    ok (cont (iter1, self2, sum1, over1))

/-- [pingo::steer::{pingo::steer::Table}::hints]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.hints_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table) (k : Std.Usize)
  (places : Slice Std.Usize) (low : Array Std.I32 256#usize) (sum : Std.I64)
  («over» : Std.I64) :
  Result (steer.Table × Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, self1, sum1, over1) => steer.Table.hints_loop0.body k places
      low iter1 self1 sum1 over1)
    (iter, self, sum, «over»)

/-- [pingo::steer::{pingo::steer::Table}::hints]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.Table.hints
  (self : steer.Table) (k : Std.Usize) (places : Slice Std.Usize)
  (low : Array Std.I32 256#usize) :
  Result Std.I64
  := do
  let (self1, sum, «over») ←
    steer.Table.hints_loop0 { start := 0#usize, «end» := 4#usize } self k
      places low 0#i64 0#i64
  let i ← 2#i64 * «over»
  let i1 ← lift (IScalar.cast .I64 self1.reach)
  let i2 ← i * i1
  let i3 ← lift (IScalar.cast .I64 self1.reach)
  let i4 ← i2 * i3
  sum + i4

/-- [pingo::steer::cost]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.cost_loop.body
  (table : steer.Table) (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (choice : Std.Usize)
  (places : Slice Std.Usize) (best : Std.I64) (score1 : Std.I64)
  (k : Std.Usize) :
  Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)
  := do
  let i ← params.K
  if k < i
  then
    if score1 < best
    then
      let a ← Array.index_usize low k
      let a1 ← steer.moved_row a near k choice
      let i1 ← steer.Table.hints table k places a1
      let score2 ← score1 + i1
      let k1 ← k + 1#usize
      ok (cont (score2, k1))
    else ok (done score1)
  else ok (done score1)

/-- [pingo::steer::cost]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.cost_loop
  (table : steer.Table) (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (choice : Std.Usize)
  (places : Slice Std.Usize) (best : Std.I64) (score1 : Std.I64)
  (k : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (score2, k1) => steer.cost_loop.body table low near choice places best
      score2 k1)
    (score1, k)

/-- [pingo::steer::cost]:
    Source: 'glaze/shared/src/steer.rs' -/
@[reducible]
def _root_.pingo.steer.cost
  (table : steer.Table) (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (choice : Std.Usize)
  (places : Slice Std.Usize) (best : Std.I64) :
  Result Std.I64
  := do
  steer.cost_loop table low near choice places best 0#i64 0#usize

/-- [pingo::steer::challenges]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.challenges_loop0_loop0.body
  (hashes : Array (Array Std.U64 4#usize) 6#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c_tilde : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c_tilde)
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) c_tilde
        { start := i, «end» := i2 }
    let a ← Array.index_usize hashes w
    let i3 ← Array.index_usize a l
    let a1 ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let c_tilde1 := index_mut_back s2
    ok (cont (iter1, c_tilde1))

/-- [pingo::steer::challenges]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.challenges_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (hashes : Array (Array Std.U64 4#usize) 6#usize) (l : Std.Usize)
  (c_tilde : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, c_tilde1) => steer.challenges_loop0_loop0.body hashes l iter1
      c_tilde1)
    (iter, c_tilde)

/-- [pingo::steer::challenges]: loop body 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.challenges_loop0_loop1.body
  (block : Slice (Array Std.U64 4#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize) × Std.Usize) ((Array Std.I64 256#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, n))
  | some t =>
    let i ← t / 8#usize
    let a ← Slice.index_usize block i
    let i1 ← Array.index_usize a l
    let i2 ← t % 8#usize
    let i3 ← 8#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let j ← lift (UScalar.cast .Usize i5)
    let i6 ← params.TAU
    if n < i6
    then
      let i7 ← params.TAU
      let i8 ← 256#usize - i7
      let i9 ← i8 + n
      if j <= i9
      then
        let i10 ← Array.index_usize c j
        let i11 ← params.TAU
        let i12 ← 256#usize - i11
        let i13 ← i12 + n
        let c1 ← Array.update c i13 i10
        let a1 ← Slice.index_usize block 0#usize
        let i14 ← Array.index_usize a1 l
        let i15 ← i14 >>> n
        let i16 ← lift (i15 &&& 1#u64)
        let i17 ← lift (UScalar.hcast .I64 i16)
        let i18 ← 2#i64 * i17
        let i19 ← 1#i64 - i18
        let a2 ← Array.update c1 j i19
        let n1 ← n + 1#usize
        ok (cont (iter1, a2, n1))
      else ok (cont (iter1, c, n))
    else ok (cont (iter1, c, n))

/-- [pingo::steer::challenges]: loop 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.challenges_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (block : Slice (Array Std.U64 4#usize)) (l : Std.Usize)
  (c : Array Std.I64 256#usize) (n : Std.Usize) :
  Result ((Array Std.I64 256#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, c1, n1) => steer.challenges_loop0_loop1.body block l iter1 c1
      n1)
    (iter, c, n)

/-- [pingo::steer::challenges]: loop body 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.challenges_loop0_loop2.body
  (long : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize long i
    let i2 ← mldsa.ring.centre i1
    let i3 ← lift (IScalar.cast .I64 i2)
    let a ← Array.update c i i3
    ok (cont (iter1, a))

/-- [pingo::steer::challenges]: loop 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.challenges_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (long : Array Std.U32 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, c1) => steer.challenges_loop0_loop2.body long iter1 c1)
    (iter, c)

/-- [pingo::steer::challenges]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.challenges_loop0.body
  (READ : Std.Usize) (hashes : Array (Array Std.U64 4#usize) 6#usize)
  (block : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Array ((Array Std.U8 64#usize) × (Array Std.I64 256#usize)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array ((Array Std.U8
    64#usize) × (Array Std.I64 256#usize)) 4#usize)) (Array ((Array Std.U8
    64#usize) × (Array Std.I64 256#usize)) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let ((c_tilde, c), index_mut_back) ← Array.index_mut_usize out l
    let c_tilde1 ←
      steer.challenges_loop0_loop0 { start := 0#usize, «end» := 6#usize }
        hashes l c_tilde
    let (c1, n) ←
      steer.challenges_loop0_loop1 { start := 8#usize, «end» := READ } block l
        c 0#usize
    let i ← params.TAU
    if n < i
    then
      let s ← glaze.params.Format.set params.FORMAT
      let s1 ← lift (Array.to_slice c_tilde1)
      let long ← mldsa.sample.challenge s s1
      let c2 ←
        steer.challenges_loop0_loop2 { start := 0#usize, «end» := 256#usize }
          c1 long
      let a := index_mut_back (c_tilde1, c2)
      ok (cont (iter1, a))
    else let a := index_mut_back (c_tilde1, c1)
         ok (cont (iter1, a))

/-- [pingo::steer::challenges]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.challenges_loop0
  (READ : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (hashes : Array (Array Std.U64 4#usize) 6#usize)
  (block : Slice (Array Std.U64 4#usize))
  (out : Array ((Array Std.U8 64#usize) × (Array Std.I64 256#usize)) 4#usize) :
  Result (Array ((Array Std.U8 64#usize) × (Array Std.I64 256#usize)) 4#usize)
  := do
  loop
    (fun (iter1, out1) => steer.challenges_loop0.body READ hashes block iter1
      out1)
    (iter, out)

/-- [pingo::steer::challenges]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.challenges
  (READ : Std.Usize) (input : Slice (Array Std.U64 4#usize)) :
  Result (Array ((Array Std.U8 64#usize) × (Array Std.I64 256#usize)) 4#usize)
  := do
  let a := Array.repeat 4#usize 0#u64
  let hashes := Array.repeat 6#usize a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut hashes)
  let f ← stream.Four.shake256 input
  let (s1, _) ← stream.Four.block f
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U64 4#usize)) s1 { «end» := 6#usize }
  let s3 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 4#usize
      core.marker.CopyU64) s s2
  let hashes1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice hashes1)
  let balls ← stream.Four.shake256 s4
  let (block, _) ← stream.Four.block balls
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 256#usize 0#i64
  let out := Array.repeat 4#usize (a1, a2)
  steer.challenges_loop0 READ { start := 0#usize, «end» := stream.LANES }
    hashes1 block out

/-- [pingo::steer::admissible]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.admissible_loop0.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (star : Array Std.I8 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I8
    768#usize)) (Array Std.I8 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done star)
  | some i =>
    let i1 ←
      if i = 0#usize
      then Array.index_usize c 0#usize
      else do
           let i2 ← 256#usize - i
           let i3 ← Array.index_usize c i2
           -. i3
    let x ← lift (IScalar.cast .I8 i1)
    let i2 ← -. x
    let i3 ← -. x
    let star1 ← Array.update star i i2
    let i4 ← 256#usize + i
    let star2 ← Array.update star1 i4 x
    let i5 ← 512#usize + i
    let a ← Array.update star2 i5 i3
    ok (cont (iter1, a))

/-- [pingo::steer::admissible]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.admissible_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (star : Array Std.I8 768#usize) :
  Result (Array Std.I8 768#usize)
  := do
  loop
    (fun (iter1, star1) => steer.admissible_loop0.body c iter1 star1)
    (iter, star)

/-- [pingo::steer::admissible]: loop body 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.admissible_loop1_loop0.body
  (row : Slice Std.I8) (iter : core.ops.range.Range Std.Usize)
  (u : Array Std.I8 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I8
    128#usize)) (Array Std.I8 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← Slice.index_usize row i
    let i3 ← lift (core.num.I8.wrapping_add i1 i2)
    let a ← Array.update u i i3
    ok (cont (iter1, a))

/-- [pingo::steer::admissible]: loop 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.admissible_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I8 128#usize)
  (row : Slice Std.I8) :
  Result (Array Std.I8 128#usize)
  := do
  loop
    (fun (iter1, u1) => steer.admissible_loop1_loop0.body row iter1 u1)
    (iter, u)

/-- [pingo::steer::admissible]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.admissible_loop1.body
  (places : Slice Std.Usize) (star : Array Std.I8 768#usize)
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I8 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I8
    128#usize)) (Array Std.I8 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some j =>
    let i ← Slice.index_usize places j
    let i1 ← Slice.index_usize places j
    let i2 ← i1 + 128#usize
    let row ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I8)) star
        { start := i, «end» := i2 }
    let u1 ←
      steer.admissible_loop1_loop0 { start := 0#usize, «end» := 128#usize } u
        row
    ok (cont (iter1, u1))

/-- [pingo::steer::admissible]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.admissible_loop1
  (iter : core.ops.range.Range Std.Usize) (places : Slice Std.Usize)
  (star : Array Std.I8 768#usize) (u : Array Std.I8 128#usize) :
  Result (Array Std.I8 128#usize)
  := do
  loop
    (fun (iter1, u1) => steer.admissible_loop1.body places star iter1 u1)
    (iter, u)

/-- [pingo::steer::admissible]: loop body 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.admissible_loop2.body
  (u : Array Std.I8 128#usize) (iter : core.ops.range.Range Std.Usize)
  (squares1 : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares1)
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Array.index_usize u i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← i2 * i4
    let squares2 ← squares1 + i5
    ok (cont (iter1, squares2))

/-- [pingo::steer::admissible]: loop 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.admissible_loop2
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I8 128#usize)
  (squares1 : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, squares2) => steer.admissible_loop2.body u iter1 squares2)
    (iter, squares1)

/-- [pingo::steer::admissible]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.admissible
  (c : Array Std.I64 256#usize) (places : Slice Std.Usize) : Result Bool := do
  let star := Array.repeat 768#usize 0#i8
  let star1 ←
    steer.admissible_loop0 { start := 0#usize, «end» := 256#usize } c star
  let u := Array.repeat 128#usize 0#i8
  let i := Slice.len places
  let u1 ←
    steer.admissible_loop1 { start := 0#usize, «end» := i } places star1 u
  let squares1 ←
    steer.admissible_loop2 { start := 0#usize, «end» := 128#usize } u1 0#i64
  let i1 ← 2#i64 * squares1
  let i2 ← Array.index_usize u1 0#usize
  let i3 ← lift (IScalar.cast .I64 i2)
  let i4 ← Array.index_usize u1 0#usize
  let i5 ← lift (IScalar.cast .I64 i4)
  let i6 ← i3 * i5
  let i7 ← i1 - i6
  let i8 ← params.TAU
  let i9 ← params.TAU
  let i10 ← i8 * i9
  let i11 ← lift (UScalar.hcast .I64 i10)
  let spread ← i7 - i11
  let i12 := Slice.len places
  let i13 ← params.TAU
  if i12 = i13
  then
    let i14 ← 10000#i64 * spread
    let i15 ← glaze.params.Format.spread_hundredths params.FORMAT
    let i16 ← glaze.params.Format.spread_hundredths params.FORMAT
    let i17 ← i15 * i16
    ok (i14 <= i17)
  else ok false

/-- [pingo::steer::terms]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.terms_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize c j
    if i != 0#i64
    then
      let i1 ← Array.index_usize c j
      if i1 > 0#i64
      then
        let i2 ← 256#usize - j
        let out1 ← alloc.vec.Vec.push out i2
        ok (cont (iter1, out1))
      else
        let i2 ← 512#usize - j
        let out1 ← alloc.vec.Vec.push out i2
        ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::steer::terms]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.terms_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => steer.terms_loop.body c iter1 out1)
    (iter, out)

/-- [pingo::steer::terms]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.terms
  (c : Array Std.I64 256#usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← params.TAU
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  steer.terms_loop { start := 0#usize, «end» := 256#usize } c out

/-- [pingo::steer::better]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.better_loop.body
  (table : steer.Table) (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) («from» : Std.Usize)
  (four : Array ((Array Std.U8 64#usize) × (Array Std.I64 256#usize)) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (first_only : Bool) (best : Std.I64)
  (pick : Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64
  256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.I64 ×
    (Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64 256#usize))))
    (Std.I64 × (Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64
    256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (best, pick))
  | some l =>
    let (c_tilde, _) ← Array.index_usize four l
    let (_, c) ← Array.index_usize four l
    let places ← steer.terms c
    if first_only
    then
      let b := core.option.Option.is_some pick
      if b
      then ok (cont (iter1, true, best, pick))
      else
        let s := alloc.vec.Vec.deref places
        let b1 ← steer.admissible c s
        if b1
        then
          if 0#i64 < best
          then
            let i ← «from» + l
            ok (cont (iter1, true, 0#i64, some (i, c_tilde, c)))
          else ok (cont (iter1, true, best, pick))
        else ok (cont (iter1, true, best, pick))
    else
      let s := alloc.vec.Vec.deref places
      let b ← steer.admissible c s
      if b
      then
        let i ← «from» + l
        let s1 := alloc.vec.Vec.deref places
        let score1 ← steer.cost table low near i s1 best
        if score1 < best
        then
          let i1 ← «from» + l
          ok (cont (iter1, false, score1, some (i1, c_tilde, c)))
        else ok (cont (iter1, false, best, pick))
      else ok (cont (iter1, false, best, pick))

/-- [pingo::steer::better]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.better_loop
  (iter : core.ops.range.Range Std.Usize) (table : steer.Table)
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) («from» : Std.Usize)
  (first_only : Bool) (best : Std.I64)
  (pick : Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64
  256#usize)))
  (four : Array ((Array Std.U8 64#usize) × (Array Std.I64 256#usize)) 4#usize)
  :
  Result (Std.I64 × (Option (Std.Usize × (Array Std.U8 64#usize) × (Array
    Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, first_only1, best1, pick1) => steer.better_loop.body table low
      near «from» four iter1 first_only1 best1 pick1)
    (iter, first_only, best, pick)

/-- [pingo::steer::better]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.better
  (table : steer.Table) (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (input : Array (Array Std.U64 4#usize) 104#usize) («from» : Std.Usize)
  (first_only : Bool) (best : Std.I64)
  (pick : Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64
  256#usize))) :
  Result (Std.I64 × (Option (Std.Usize × (Array Std.U8 64#usize) × (Array
    Std.I64 256#usize))))
  := do
  let s ← lift (Array.to_slice input)
  let four ← steer.challenges 136#usize s
  steer.better_loop { start := 0#usize, «end» := stream.LANES } table low near
    «from» first_only best pick four

/-- [pingo::steer::moved_words]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.moved_words_loop0_loop0.body
  (high : Slice (Array Std.U32 256#usize)) (other : Array Std.U32 6#usize)
  («from» : Std.Usize) (n : Std.Usize) (k : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U64 4#usize) 104#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 104#usize)) (Array (Array Std.U64 4#usize) 104#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some l =>
    let i1 ← «from» + l
    let i2 ← i1 >>> n
    let i3 ← lift (i2 &&& 1#usize)
    if i3 = 1#usize
    then
      let a ← Slice.index_usize high k
      let i4 ← Array.index_usize a i
      let i5 ← Array.index_usize other n
      let i6 ← lift (i4 ^^^ i5)
      let i7 ← lift (UScalar.cast .U64 i6)
      let i8 ← i % 16#usize
      let i9 ← 4#usize * i8
      let i10 ← i7 <<< i9
      let i11 ← 16#usize * k
      let i12 ← 8#usize + i11
      let i13 ← i / 16#usize
      let i14 ← i12 + i13
      let a1 ← Array.index_usize input i14
      let i15 ← Array.index_usize a1 l
      let i16 ← lift (i15 ^^^ i10)
      let (a2, index_mut_back) ← Array.index_mut_usize input i14
      let a3 ← Array.update a2 l i16
      let a4 := index_mut_back a3
      ok (cont (iter1, a4))
    else ok (cont (iter1, input))

/-- [pingo::steer::moved_words]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.moved_words_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (high : Slice (Array Std.U32 256#usize)) (other : Array Std.U32 6#usize)
  («from» : Std.Usize) (input : Array (Array Std.U64 4#usize) 104#usize)
  (n : Std.Usize) (k : Std.Usize) (i : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 104#usize)
  := do
  loop
    (fun (iter1, input1) => steer.moved_words_loop0_loop0.body high other
      «from» n k i iter1 input1)
    (iter, input)

/-- [pingo::steer::moved_words]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.moved_words_loop0.body
  (high : Slice (Array Std.U32 256#usize))
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U64 4#usize) 104#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 104#usize)) (Array (Array Std.U64 4#usize) 104#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some n =>
    let (_, k, _) ← Array.index_usize near n
    let (_, _, i) ← Array.index_usize near n
    let input1 ←
      steer.moved_words_loop0_loop0 { start := 0#usize, «end» := stream.LANES }
        high other «from» input n k i
    ok (cont (iter1, input1))

/-- [pingo::steer::moved_words]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.moved_words_loop0
  (iter : core.ops.range.Range Std.Usize)
  (high : Slice (Array Std.U32 256#usize))
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize) («from» : Std.Usize)
  (input : Array (Array Std.U64 4#usize) 104#usize) :
  Result (Array (Array Std.U64 4#usize) 104#usize)
  := do
  loop
    (fun (iter1, input1) => steer.moved_words_loop0.body high near other «from»
      iter1 input1)
    (iter, input)

/-- [pingo::steer::moved_words]:
    Source: 'glaze/shared/src/steer.rs' -/
@[reducible]
def _root_.pingo.steer.moved_words
  (plain : Array (Array Std.U64 4#usize) 104#usize)
  (high : Slice (Array Std.U32 256#usize))
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize) («from» : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 104#usize)
  := do
  steer.moved_words_loop0 { start := 0#usize, «end» := 6#usize } high near
    other «from» plain

/-- [pingo::steer::words]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.words_loop0_loop0.body
  (mu : Array Std.U8 64#usize) (high : Slice (Array Std.U32 256#usize))
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some j =>
    let part ←
      if w < 8#usize
      then
        do
        let i ← 8#usize * w
        let i1 ← j / 2#usize
        let i2 ← i + i1
        let i3 ← Array.index_usize mu i2
        let i4 ← j % 2#usize
        let i5 ← 4#usize * i4
        let i6 ← i3 >>> i5
        let i7 ← lift (UScalar.cast .U32 i6)
        ok (i7 &&& 15#u32)
      else
        do
        let i ← w - 8#usize
        let i1 ← i / 16#usize
        let i2 ← w - 8#usize
        let i3 ← i2 % 16#usize
        let i4 ← 16#usize * i3
        let i5 ← i4 + j
        let a ← Slice.index_usize high i1
        Array.index_usize a i5
    let i ← lift (UScalar.cast .U64 part)
    let i1 ← 4#usize * j
    let i2 ← i <<< i1
    let word1 ← lift (word ||| i2)
    ok (cont (iter1, word1))

/-- [pingo::steer::words]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.words_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (mu : Array Std.U8 64#usize)
  (high : Slice (Array Std.U32 256#usize)) (w : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => steer.words_loop0_loop0.body mu high w iter1 word1)
    (iter, word)

/-- [pingo::steer::words]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.words_loop0.body
  (mu : Array Std.U8 64#usize) (high : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (plain : Array (Array Std.U64 4#usize) 104#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 104#usize)) (Array (Array Std.U64 4#usize) 104#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plain)
  | some w =>
    let word ←
      steer.words_loop0_loop0 { start := 0#usize, «end» := 16#usize } mu high w
        0#u64
    let a := Array.repeat 4#usize word
    let a1 ← Array.update plain w a
    ok (cont (iter1, a1))

/-- [pingo::steer::words]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.words_loop0
  (iter : core.ops.range.Range Std.Usize) (mu : Array Std.U8 64#usize)
  (high : Slice (Array Std.U32 256#usize))
  (plain : Array (Array Std.U64 4#usize) 104#usize) :
  Result (Array (Array Std.U64 4#usize) 104#usize)
  := do
  loop
    (fun (iter1, plain1) => steer.words_loop0.body mu high iter1 plain1)
    (iter, plain)

/-- [pingo::steer::words]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.words
  (mu : Array Std.U8 64#usize) (high : Slice (Array Std.U32 256#usize)) :
  Result (Array (Array Std.U64 4#usize) 104#usize)
  := do
  let a := Array.repeat 4#usize 0#u64
  let plain := Array.repeat 104#usize a
  let i ← params.K
  let i1 ← 16#usize * i
  let i2 ← 8#usize + i1
  steer.words_loop0 { start := 0#usize, «end» := i2 } mu high plain

/-- [pingo::steer::others]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.others_loop.body
  (high : Slice (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (other : Array Std.U32 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    6#usize)) (Array Std.U32 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done other)
  | some n =>
    let (_, k, _) ← Array.index_usize near n
    let (_, _, i) ← Array.index_usize near n
    let a ← Slice.index_usize high k
    let i1 ← Array.index_usize a i
    let a1 ← Array.index_usize low k
    let i2 ← Array.index_usize a1 i
    let i3 ← if i2 >= 0#i32
             then ok 1#u32
             else ok 15#u32
    let i4 ← i1 + i3
    let i5 ← i4 % 16#u32
    let a2 ← Array.update other n i5
    ok (cont (iter1, a2))

/-- [pingo::steer::others]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.others_loop
  (iter : core.ops.range.Range Std.Usize)
  (high : Slice (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize) :
  Result (Array Std.U32 6#usize)
  := do
  loop
    (fun (iter1, other1) => steer.others_loop.body high low near iter1 other1)
    (iter, other)

/-- [pingo::steer::others]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.others
  (high : Slice (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) :
  Result (Array Std.U32 6#usize)
  := do
  let other := Array.repeat 6#usize 0#u32
  steer.others_loop { start := 0#usize, «end» := 6#usize } high low near other

/-- [pingo::steer::rank]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.rank_loop.body
  (size : Std.I32) (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (n : Std.Usize) :
  Result (ControlFlow ((Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) ×
    Std.Usize) ((Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) × Std.Usize))
  := do
  if n > 0#usize
  then
    let i ← n - 1#usize
    let (i1, _, _) ← Array.index_usize near i
    if size > i1
    then
      if n < 6#usize
      then
        let i2 ← n - 1#usize
        let t ← Array.index_usize near i2
        let a ← Array.update near n t
        let n1 ← n - 1#usize
        ok (cont (a, n1))
      else let n1 ← n - 1#usize
           ok (cont (near, n1))
    else ok (done (near, n))
  else ok (done (near, n))

/-- [pingo::steer::rank]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.rank_loop
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (size : Std.I32)
  (n : Std.Usize) :
  Result ((Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) × Std.Usize)
  := do
  loop
    (fun (near1, n1) => steer.rank_loop.body size near1 n1)
    (near, n)

/-- [pingo::steer::rank]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.rank
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (size : Std.I32)
  (k : Std.Usize) (i : Std.Usize) :
  Result (Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  := do
  let (near1, n) ← steer.rank_loop near size 6#usize
  if n < 6#usize
  then Array.update near1 n (size, k, i)
  else ok near1

/-- [pingo::steer::nearest]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.nearest_loop0_loop0.body
  (low : Array (Array Std.I32 256#usize) 6#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Std.I32 ×
    Std.Usize × Std.Usize) 6#usize)) (Array (Std.I32 × Std.Usize × Std.Usize)
    6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done near)
  | some i =>
    let a ← Array.index_usize low k
    let i1 ← Array.index_usize a i
    let i2 ← core.num.I32.abs i1
    let near1 ← steer.rank near i2 k i
    ok (cont (iter1, near1))

/-- [pingo::steer::nearest]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.nearest_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) (k : Std.Usize) :
  Result (Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  := do
  loop
    (fun (iter1, near1) => steer.nearest_loop0_loop0.body low k iter1 near1)
    (iter, near)

/-- [pingo::steer::nearest]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.nearest_loop0.body
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Std.I32 ×
    Std.Usize × Std.Usize) 6#usize)) (Array (Std.I32 × Std.Usize × Std.Usize)
    6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done near)
  | some k =>
    let near1 ←
      steer.nearest_loop0_loop0 { start := 0#usize, «end» := 256#usize } low
        near k
    ok (cont (iter1, near1))

/-- [pingo::steer::nearest]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.nearest_loop0
  (iter : core.ops.range.Range Std.Usize)
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize) :
  Result (Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  := do
  loop
    (fun (iter1, near1) => steer.nearest_loop0.body low iter1 near1)
    (iter, near)

/-- [pingo::steer::nearest]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.nearest
  (low : Array (Array Std.I32 256#usize) 6#usize) :
  Result (Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  := do
  let near := Array.repeat 6#usize ((-1)#i32, 0#usize, 0#usize)
  let i ← params.K
  steer.nearest_loop0 { start := 0#usize, «end» := i } low near

/-- [pingo::steer::turned]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.turned
  (a : Array Std.U32 256#usize) (e : Std.Usize) (i : Std.Usize) :
  Result Std.U32
  := do
  let i1 ← i + 512#usize
  let i2 ← i1 - e
  let «at» ← i2 % 512#usize
  if «at» < 256#usize
  then Array.index_usize a «at»
  else
    let i3 ← «at» - 256#usize
    let i4 ← Array.index_usize a i3
    mldsa.ring.sub 0#u32 i4

/-- [pingo::steer::parts]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.parts_loop0_loop0.body
  (table : steer.Table) (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (e : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (Array (Array Std.I32 256#usize) 6#usize))
    (steer.Table × (alloc.vec.Vec (Array Std.U32 256#usize)) × (Array (Array
    Std.I32 256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (table, high, low))
  | some i =>
    let v ← Array.index_usize table.columns 0#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v k
    let i1 ← steer.turned a e i
    let v1 ← Array.index_usize table.columns 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v1 k
    let i2 ← steer.turned a1 b i
    let shift ← mldsa.ring.add i1 i2
    let s ← glaze.params.Format.set params.FORMAT
    let a2 ← Slice.index_usize w k
    let i3 ← Array.index_usize a2 i
    let i4 ← mldsa.ring.add i3 shift
    let (r1, r0) ← mldsa.round.decompose s i4
    let (a3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) high k
    let a4 ← Array.update a3 i r1
    let (a5, index_mut_back1) ← Array.index_mut_usize low k
    let a6 ← Array.update a5 i r0
    let a7 := index_mut_back1 a6
    let v2 := index_mut_back a4
    ok (cont (iter1, v2, a7))

/-- [pingo::steer::parts]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.parts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (table : steer.Table)
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize) (e : Std.Usize)
  (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize) (k : Std.Usize) :
  Result (steer.Table × (alloc.vec.Vec (Array Std.U32 256#usize)) × (Array
    (Array Std.I32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, high1, low1) => steer.parts_loop0_loop0.body table w b e k
      iter1 high1 low1)
    (iter, high, low)

/-- [pingo::steer::parts]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.parts_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (table : steer.Table)
  (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table ×
    (alloc.vec.Vec (Array Std.U32 256#usize)) × (Array (Array Std.I32
    256#usize) 6#usize)) ((alloc.vec.Vec (Array Std.U32 256#usize)) × (Array
    (Array Std.I32 256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some k =>
    let (table1, high1, low1) ←
      steer.parts_loop0_loop0 { start := 0#usize, «end» := 256#usize } table w
        b e high low k
    ok (cont (iter1, table1, high1, low1))

/-- [pingo::steer::parts]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.parts_loop0
  (iter : core.ops.range.Range Std.Usize) (table : steer.Table)
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize) (e : Std.Usize)
  (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (Array (Array Std.I32
    256#usize) 6#usize))
  := do
  loop
    (fun (iter1, table1, high1, low1) => steer.parts_loop0.body w b e iter1
      table1 high1 low1)
    (iter, table, high, low)

/-- [pingo::steer::parts]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.parts
  (table : steer.Table) (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (e : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (Array (Array Std.I32
    256#usize) 6#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.K
  let high ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let a1 := Array.repeat 256#usize 0#i32
  let low := Array.repeat 6#usize a1
  let i1 ← params.K
  steer.parts_loop0 { start := 0#usize, «end» := i1 } table w b e high low

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.edges_loop0_loop0.body
  (self : steer.Table) (a : Array Std.U8 256#usize) (b : Slice Std.U8)
  (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (steer.Table × (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let i1 ← 32#usize * part
    let i2 ← i1 + i
    let i3 ← Array.index_usize a i2
    let i4 ← 32#usize * part
    let i5 ← i4 + i
    let i6 ← Slice.index_usize b i5
    let u ← lift (core.num.U8.wrapping_add i3 i6)
    let i7 ← core.num.U8.wrapping_neg u
    let i8 ← core.cmp.Ord.min.trait_default core.cmp.OrdU8 u i7
    let i9 ← lift (core.num.U8.saturating_sub self.near i8)
    let a1 ← Array.update x i i9
    ok (cont (iter1, a1))

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.edges_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (a : Array Std.U8 256#usize) (b : Slice Std.U8) (part : Std.Usize)
  (x : Array Std.U8 32#usize) :
  Result (steer.Table × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, x1) => steer.Table.edges_loop0_loop0.body self a b part iter1
      x1)
    (iter, x)

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop body 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.edges_loop0_loop1.body
  (x : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U16 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    32#usize)) (Array Std.U16 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← Array.index_usize x i
    let i3 ← lift (UScalar.cast .U16 i2)
    let i4 ← Array.index_usize x i
    let i5 ← lift (UScalar.cast .U16 i4)
    let i6 ← lift (core.num.U16.wrapping_mul i3 i5)
    let i7 ← lift (core.num.U16.wrapping_add i1 i6)
    let a ← Array.update sums i i7
    ok (cont (iter1, a))

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.edges_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 32#usize)
  (x : Array Std.U8 32#usize) :
  Result (Array Std.U16 32#usize)
  := do
  loop
    (fun (iter1, sums1) => steer.Table.edges_loop0_loop1.body x iter1 sums1)
    (iter, sums)

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.edges_loop0.body
  (a : Array Std.U8 256#usize) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (sums : Array Std.U16 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × (Array
    Std.U16 32#usize)) (Array Std.U16 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some part =>
    let x := Array.repeat 32#usize 0#u8
    let (self1, x1) ←
      steer.Table.edges_loop0_loop0 { start := 0#usize, «end» := 32#usize }
        self a b part x
    let sums1 ←
      steer.Table.edges_loop0_loop1 { start := 0#usize, «end» := 32#usize }
        sums x1
    ok (cont (iter1, self1, sums1))

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.edges_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (a : Array Std.U8 256#usize) (b : Slice Std.U8)
  (sums : Array Std.U16 32#usize) :
  Result (Array Std.U16 32#usize)
  := do
  loop
    (fun (iter1, self1, sums1) => steer.Table.edges_loop0.body a b iter1 self1
      sums1)
    (iter, self, sums)

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop body 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.edges_loop1.body
  (sums : Array Std.U16 32#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← lift (UScalar.cast .U32 i1)
    let sum1 ← lift (core.num.U32.wrapping_add sum i2)
    ok (cont (iter1, sum1))

/-- [pingo::steer::{pingo::steer::Table}::edges]: loop 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.edges_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 32#usize)
  (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => steer.Table.edges_loop1.body sums iter1 sum1)
    (iter, sum)

/-- [pingo::steer::{pingo::steer::Table}::edges]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.Table.edges
  (self : steer.Table) (a : Array Std.U8 256#usize) (b : Slice Std.U8) :
  Result Std.U32
  := do
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := 256#usize }
  let sums := Array.repeat 32#usize 0#u16
  let sums1 ←
    steer.Table.edges_loop0 { start := 0#usize, «end» := 8#usize } self a b1
      sums
  steer.Table.edges_loop1 { start := 0#usize, «end» := 32#usize } sums1 0#u32

/-- [pingo::steer::coarse]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.coarse (v : Std.U16) : Result Std.U8 := do
  let i ← lift (core.num.U16.wrapping_add v 8#u16)
  let i1 ← i >>> 4#i32
  ok (UScalar.cast .U8 i1)

/-- [pingo::steer::phase]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.phase (x : Std.U32) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← i <<< 16#i32
  let i2 ← steer.Q
  let i3 ← i2 / 2#u64
  let i4 ← i1 + i3
  let i5 ← steer.Q
  let i6 ← i4 / i5
  ok (UScalar.cast .U16 i6)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.best_offset_loop0_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (phases : Array (Array Std.U16 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 6#usize)) (Array (Array Std.U16 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phases)
  | some i =>
    let a ← Slice.index_usize w k
    let i1 ← Array.index_usize a i
    let i2 ← steer.phase i1
    let i3 ← lift (core.num.U16.wrapping_add i2 2048#u16)
    let (a1, index_mut_back) ← Array.index_mut_usize phases k
    let a2 ← Array.update a1 i i3
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.best_offset_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (phases : Array (Array Std.U16 256#usize) 6#usize) (k : Std.Usize) :
  Result (Array (Array Std.U16 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, phases1) => steer.Table.best_offset_loop0_loop0.body w k iter1
      phases1)
    (iter, phases)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.best_offset_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (phases : Array (Array Std.U16 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 6#usize)) (Array (Array Std.U16 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phases)
  | some k =>
    let phases1 ←
      steer.Table.best_offset_loop0_loop0
        { start := 0#usize, «end» := 256#usize } w phases k
    ok (cont (iter1, phases1))

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.best_offset_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (phases : Array (Array Std.U16 256#usize) 6#usize) :
  Result (Array (Array Std.U16 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, phases1) => steer.Table.best_offset_loop0.body w iter1
      phases1)
    (iter, phases)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop body 4:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.best_offset_loop1_loop0_loop0.body
  (self : steer.Table) (phases : Array (Array Std.U16 256#usize) 6#usize)
  (b : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (places : Array (Array Std.U8 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    256#usize) 6#usize)) (steer.Table × (Array (Array Std.U8 256#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, places))
  | some i =>
    let a ← Array.index_usize phases k
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        512#usize)) self.second k
    let i2 ← 256#usize - b
    let i3 ← i2 + i
    let i4 ← Array.index_usize a1 i3
    let i5 ← lift (core.num.U16.wrapping_add i1 i4)
    let i6 ← steer.coarse i5
    let (a2, index_mut_back) ← Array.index_mut_usize places k
    let a3 ← Array.update a2 i i6
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop 4:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.best_offset_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (phases : Array (Array Std.U16 256#usize) 6#usize)
  (places : Array (Array Std.U8 256#usize) 6#usize) (b : Std.Usize)
  (k : Std.Usize) :
  Result (steer.Table × (Array (Array Std.U8 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, places1) => steer.Table.best_offset_loop1_loop0_loop0.body
      self phases b k iter1 places1)
    (iter, places)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop body 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.best_offset_loop1_loop0.body
  (phases : Array (Array Std.U16 256#usize) 6#usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (places : Array (Array Std.U8 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × (Array
    (Array Std.U8 256#usize) 6#usize)) (steer.Table × (Array (Array Std.U8
    256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, places))
  | some k =>
    let (self1, places1) ←
      steer.Table.best_offset_loop1_loop0_loop0
        { start := 0#usize, «end» := 256#usize } self phases places b k
    ok (cont (iter1, self1, places1))

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop 3:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.best_offset_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (phases : Array (Array Std.U16 256#usize) 6#usize)
  (places : Array (Array Std.U8 256#usize) 6#usize) (b : Std.Usize) :
  Result (steer.Table × (Array (Array Std.U8 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, self1, places1) => steer.Table.best_offset_loop1_loop0.body
      phases b iter1 self1 places1)
    (iter, self, places)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop body 6:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.best_offset_loop1_loop1_loop0.body
  (self : steer.Table) (best : Std.U32)
  (places : Array (Array Std.U8 256#usize) 6#usize) (e : Std.Usize)
  (score1 : Std.U32) (k : Std.Usize) :
  Result (ControlFlow (Std.U32 × Std.Usize) (steer.Table × Std.U32))
  := do
  let i ← params.K
  if k < i
  then
    if score1 < best
    then
      let a ← Array.index_usize places k
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 768#usize)) self.first k
      let i1 ← 512#usize - e
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a1
          { start := i1 }
      let i2 ← steer.Table.edges self a s
      let score2 ← score1 + i2
      let k1 ← k + 1#usize
      ok (cont (score2, k1))
    else ok (done (self, score1))
  else ok (done (self, score1))

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop 6:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.best_offset_loop1_loop1_loop0
  (self : steer.Table) (best : Std.U32)
  (places : Array (Array Std.U8 256#usize) 6#usize) (e : Std.Usize)
  (score1 : Std.U32) (k : Std.Usize) :
  Result (steer.Table × Std.U32)
  := do
  loop
    (fun (score2, k1) => steer.Table.best_offset_loop1_loop1_loop0.body self
      best places e score2 k1)
    (score1, k)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop body 5:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.best_offset_loop1_loop1.body
  (places : Array (Array Std.U8 256#usize) 6#usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table) (best : Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × Std.U32
    × Std.Usize × Std.Usize) (steer.Table × Std.U32 × Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, best, i, i1))
  | some e =>
    let (self1, score1) ←
      steer.Table.best_offset_loop1_loop1_loop0 self best places e 0#u32
        0#usize
    if score1 < best
    then ok (cont (iter1, self1, score1, b, e))
    else ok (cont (iter1, self1, best, i, i1))

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop 5:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.best_offset_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table) (best : Std.U32)
  (i : Std.Usize) (i1 : Std.Usize)
  (places : Array (Array Std.U8 256#usize) 6#usize) (b : Std.Usize) :
  Result (steer.Table × Std.U32 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, self1, best1, i2, i3) =>
      steer.Table.best_offset_loop1_loop1.body places b iter1 self1 best1 i2
      i3)
    (iter, self, best, i, i1)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop body 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.best_offset_loop1.body
  (phases : Array (Array Std.U16 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table) (best : Std.U32)
  (i : Std.Usize) (i1 : Std.Usize)
  (places : Array (Array Std.U8 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × Std.U32
    × Std.Usize × Std.Usize × (Array (Array Std.U8 256#usize) 6#usize))
    (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, i1))
  | some b =>
    let i2 ← params.K
    let (self1, places1) ←
      steer.Table.best_offset_loop1_loop0 { start := 0#usize, «end» := i2 }
        self phases places b
    let (self2, best1, i3, i4) ←
      steer.Table.best_offset_loop1_loop1
        { start := 0#usize, «end» := 512#usize } self1 best i i1 places1 b
    ok (cont (iter1, self2, best1, i3, i4, places1))

/-- [pingo::steer::{pingo::steer::Table}::best_offset]: loop 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.best_offset_loop1
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (phases : Array (Array Std.U16 256#usize) 6#usize) (best : Std.U32)
  (i : Std.Usize) (i1 : Std.Usize)
  (places : Array (Array Std.U8 256#usize) 6#usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, self1, best1, i2, i3, places1) =>
      steer.Table.best_offset_loop1.body phases iter1 self1 best1 i2 i3
      places1)
    (iter, self, best, i, i1, places)

/-- [pingo::steer::{pingo::steer::Table}::best_offset]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.Table.best_offset
  (self : steer.Table) (w : Slice (Array Std.U32 256#usize)) :
  Result (Std.Usize × Std.Usize)
  := do
  let a := Array.repeat 256#usize 0#u16
  let phases := Array.repeat 6#usize a
  let i ← params.K
  let phases1 ←
    steer.Table.best_offset_loop0 { start := 0#usize, «end» := i } w phases
  let a1 := Array.repeat 256#usize 0#u8
  let places := Array.repeat 6#usize a1
  steer.Table.best_offset_loop1 { start := 0#usize, «end» := 8#usize } self
    phases1 core.num.U32.MAX 0#usize 0#usize places

/-- [pingo::steer::steer]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.steer_loop0.body
  (table : steer.Table) (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize)
  (plain : Array (Array Std.U64 4#usize) 104#usize) (first_only : Bool)
  (best : Std.I64)
  (pick : Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64
  256#usize))) («from» : Std.Usize) :
  Result (ControlFlow (Bool × Std.I64 × (Option (Std.Usize × (Array Std.U8
    64#usize) × (Array Std.I64 256#usize))) × Std.Usize) (Option (Std.Usize ×
    (Array Std.U8 64#usize) × (Array Std.I64 256#usize))))
  := do
  if «from» < 64#usize
  then
    if first_only
    then
      let b := core.option.Option.is_some pick
      if b
      then ok (done pick)
      else
        let s := alloc.vec.Vec.deref high
        let input ← steer.moved_words plain s near other «from»
        let (best1, pick1) ←
          steer.better table low near input «from» true best pick
        let from1 ← «from» + stream.LANES
        ok (cont (true, best1, pick1, from1))
    else
      let s := alloc.vec.Vec.deref high
      let input ← steer.moved_words plain s near other «from»
      let (best1, pick1) ←
        steer.better table low near input «from» false best pick
      let from1 ← «from» + stream.LANES
      ok (cont (false, best1, pick1, from1))
  else ok (done pick)

/-- [pingo::steer::steer]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.steer_loop0
  (table : steer.Table) (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : Array (Array Std.I32 256#usize) 6#usize)
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize)
  (plain : Array (Array Std.U64 4#usize) 104#usize) (first_only : Bool)
  (best : Std.I64)
  (pick : Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64
  256#usize))) («from» : Std.Usize) :
  Result (Option (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I64
    256#usize)))
  := do
  loop
    (fun (first_only1, best1, pick1, from1) => steer.steer_loop0.body table
      high low near other plain first_only1 best1 pick1 from1)
    (first_only, best, pick, «from»)

/-- [pingo::steer::steer]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.steer_loop1.body
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize) (choice : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some n =>
    let i ← choice >>> n
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let i2 ← Array.index_usize other n
      let (_, i3, _) ← Array.index_usize near n
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) high i3
      let (_, _, i4) ← Array.index_usize near n
      let a1 ← Array.update a i4 i2
      let v := index_mut_back a1
      ok (cont (iter1, v))
    else ok (cont (iter1, high))

/-- [pingo::steer::steer]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.steer_loop1
  (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (near : Array (Std.I32 × Std.Usize × Std.Usize) 6#usize)
  (other : Array Std.U32 6#usize) (choice : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, high1) => steer.steer_loop1.body near other choice iter1
      high1)
    (iter, high)

/-- [pingo::steer::steer]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.steer
  (table : steer.Table) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize) :
  Result (Option glaze.steer.Pick)
  := do
  let w ← glaze.steer.summed params.CELL cells t
  let s := alloc.vec.Vec.deref w
  let (b, e) ← steer.Table.best_offset table s
  let s1 := alloc.vec.Vec.deref w
  let (high, low) ← steer.parts table s1 b e
  let near ← steer.nearest low
  let s2 := alloc.vec.Vec.deref high
  let other ← steer.others s2 low near
  let s3 := alloc.vec.Vec.deref high
  let plain ← steer.words mu s3
  let a ← Slice.index_usize cells 0#usize
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (i &&& 15#u16)
  let pick ←
    steer.steer_loop0 table high low near other plain (i1 = 0#u16)
      core.num.I64.MAX none 0#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch pick
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (choice, c_tilde, c) := val
    let high1 ←
      steer.steer_loop1 { start := 0#usize, «end» := 6#usize } high near other
        choice
    ok (some { offset := (e, b), first := none, w1 := high1, c_tilde, c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      glaze.steer.Pick residual

/-- [pingo::steer::{pingo::steer::Table}::new]: loop body 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.new_loop0_loop0.body
  (p : glaze.fips.Public) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (columns : Array (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    (Array Std.U32 256#usize)) 2#usize)) (glaze.fips.Public × (Array
    (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, columns))
  | some s =>
    let a ← Array.index_usize p.a.rows r
    let a1 ← Array.index_usize a s
    let a2 ← mldsa.ring.intt a1
    let (v, index_mut_back) ← Array.index_mut_usize columns s
    let v1 ← alloc.vec.Vec.push v a2
    let a3 := index_mut_back v1
    ok (cont (iter1, a3))

/-- [pingo::steer::{pingo::steer::Table}::new]: loop 1:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : glaze.fips.Public)
  (columns : Array (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize)
  (r : Std.Usize) :
  Result (glaze.fips.Public × (Array (alloc.vec.Vec (Array Std.U32 256#usize))
    2#usize))
  := do
  loop
    (fun (iter1, columns1) => steer.Table.new_loop0_loop0.body p r iter1
      columns1)
    (iter, columns)

/-- [pingo::steer::{pingo::steer::Table}::new]: loop body 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.new_loop0_loop1.body
  (p : glaze.fips.Public)
  (columns : Array (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 512#usize))
  (low : alloc.vec.Vec (Array Std.I32 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16 512#usize)) ×
    (alloc.vec.Vec (Array Std.I32 768#usize))) (glaze.fips.Public ×
    (alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16
    512#usize)) × (alloc.vec.Vec (Array Std.I32 768#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, first, second, low))
  | some i =>
    let v ← Array.index_usize columns 0#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v r
    let i1 ← Array.index_usize a i
    let one ← steer.phase i1
    let v1 ← Array.index_usize columns 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v1 r
    let i2 ← Array.index_usize a1 i
    let two ← steer.phase i2
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) p.t0 r
    let i3 ← Array.index_usize a2 i
    let t ← lift (IScalar.cast .I32 i3)
    let plus ← steer.coarse one
    let i4 ← core.num.U16.wrapping_neg one
    let minus ← steer.coarse i4
    let (a3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 768#usize)) first r
    let a4 ← Array.update a3 i plus
    let first1 := index_mut_back a4
    let (a5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 768#usize)) first1 r
    let i5 ← 256#usize + i
    let a6 ← Array.update a5 i5 minus
    let first2 := index_mut_back1 a6
    let (a7, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 768#usize)) first2 r
    let i6 ← 512#usize + i
    let a8 ← Array.update a7 i6 plus
    let i7 ← core.num.U16.wrapping_neg two
    let (a9, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 512#usize)) second r
    let a10 ← Array.update a9 i i7
    let second1 := index_mut_back3 a10
    let (a11, index_mut_back4) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 512#usize)) second1 r
    let i8 ← 256#usize + i
    let a12 ← Array.update a11 i8 two
    let i9 ← -. t
    let i10 ← -. t
    let (a13, index_mut_back5) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 768#usize)) low r
    let a14 ← Array.update a13 i i9
    let low1 := index_mut_back5 a14
    let (a15, index_mut_back6) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 768#usize)) low1 r
    let i11 ← 256#usize + i
    let a16 ← Array.update a15 i11 t
    let low2 := index_mut_back6 a16
    let (a17, index_mut_back7) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 768#usize)) low2 r
    let i12 ← 512#usize + i
    let a18 ← Array.update a17 i12 i10
    let v2 := index_mut_back7 a18
    let v3 := index_mut_back4 a12
    let v4 := index_mut_back2 a8
    ok (cont (iter1, v4, v3, v2))

/-- [pingo::steer::{pingo::steer::Table}::new]: loop 2:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.new_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (p : glaze.fips.Public)
  (first : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 512#usize))
  (low : alloc.vec.Vec (Array Std.I32 768#usize))
  (columns : Array (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize)
  (r : Std.Usize) :
  Result (glaze.fips.Public × (alloc.vec.Vec (Array Std.U8 768#usize)) ×
    (alloc.vec.Vec (Array Std.U16 512#usize)) × (alloc.vec.Vec (Array Std.I32
    768#usize)))
  := do
  loop
    (fun (iter1, first1, second1, low1) => steer.Table.new_loop0_loop1.body p
      columns r iter1 first1 second1 low1)
    (iter, first, second, low)

/-- [pingo::steer::{pingo::steer::Table}::new]: loop body 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop_body]
def _root_.pingo.steer.Table.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (p : glaze.fips.Public)
  (first : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 512#usize))
  (low : alloc.vec.Vec (Array Std.I32 768#usize))
  (columns : Array (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.fips.Public ×
    (alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16
    512#usize)) × (alloc.vec.Vec (Array Std.I32 768#usize)) × (Array
    (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize)) ((alloc.vec.Vec (Array
    Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16 512#usize)) ×
    (alloc.vec.Vec (Array Std.I32 768#usize)) × (Array (alloc.vec.Vec (Array
    Std.U32 256#usize)) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second, low, columns))
  | some r =>
    let (p1, columns1) ←
      steer.Table.new_loop0_loop0 { start := 0#usize, «end» := 2#usize } p
        columns r
    let (p2, first1, second1, low1) ←
      steer.Table.new_loop0_loop1 { start := 0#usize, «end» := 256#usize } p1
        first second low columns1 r
    ok (cont (iter1, p2, first1, second1, low1, columns1))

/-- [pingo::steer::{pingo::steer::Table}::new]: loop 0:
    Source: 'glaze/shared/src/steer.rs' -/
@[rust_loop]
def _root_.pingo.steer.Table.new_loop0
  (iter : core.ops.range.Range Std.Usize) (p : glaze.fips.Public)
  (first : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 512#usize))
  (low : alloc.vec.Vec (Array Std.I32 768#usize))
  (columns : Array (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize) :
  Result ((alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array
    Std.U16 512#usize)) × (alloc.vec.Vec (Array Std.I32 768#usize)) × (Array
    (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize))
  := do
  loop
    (fun (iter1, p1, first1, second1, low1, columns1) =>
      steer.Table.new_loop0.body iter1 p1 first1 second1 low1 columns1)
    (iter, p, first, second, low, columns)

/-- [pingo::steer::{pingo::steer::Table}::new]:
    Source: 'glaze/shared/src/steer.rs' -/
def _root_.pingo.steer.Table.new
  (p : glaze.fips.Public) (hidden : Std.I64) : Result steer.Table := do
  massert (0#i64 < hidden)
  massert (hidden <= 50000#i64)
  let a := Array.repeat 768#usize 0#u8
  let i ← params.K
  let first ←
    alloc.vec.from_elem (core.clone.CloneArray 768#usize core.clone.CloneU8) a
      i
  let a1 := Array.repeat 512#usize 0#u16
  let i1 ← params.K
  let second ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize core.clone.CloneU16)
      a1 i1
  let a2 := Array.repeat 768#usize 0#i32
  let i2 ← params.K
  let low ←
    alloc.vec.from_elem (core.clone.CloneArray 768#usize core.clone.CloneI32)
      a2 i2
  let i3 ← params.K
  let (first1, second1, low1, columns) ←
    steer.Table.new_loop0 { start := 0#usize, «end» := i3 } p first second low
      (Array.make 2#usize [
        alloc.vec.Vec.new (Array Std.U32 256#usize), alloc.vec.Vec.new (Array
        Std.U32 256#usize)
        ])
  let i4 ← hidden * hidden
  let i5 ← 1#i64 <<< 26#i32
  let i6 ← 49#i64 * i5
  let i7 ← i6 / 12#i64
  let i8 ← i4 + i7
  let width ← core.num.I64.isqrt i8
  let i9 ← width * 24#i64
  let i10 ← i9 / 10#i64
  let i11 ← i10 <<< 16#i32
  let i12 ← steer.Q
  let i13 ← lift (UScalar.hcast .I64 i12)
  let i14 ← i11 / i13
  let i15 ← i14 >>> 4#i32
  let near ← lift (IScalar.hcast .U8 i15)
  let i16 ← hidden * 24#i64
  let i17 ← i16 / 10#i64
  let i18 ← lift (IScalar.cast .I32 i17)
  ok
    {
      first := first1,
      second := second1,
      columns,
      low := low1,
      near,
      reach := i18
    }

end pingo
