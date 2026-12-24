-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Fips
import Rust.MoulinCore.Funs.Lift
import Rust.MoulinCore.Funs.Secret
import Rust.MoulinCore.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::pick::OFFSETS]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.pick.OFFSETS : Result Std.Usize := 1#usize <<< 13#i32

/-- [moulin_core::pick::RANKED]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.pick.RANKED : Std.Usize := 16#usize

/-- [moulin_core::pick::FILTER]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.pick.FILTER : Std.I64 := 1250#i64

/-- [moulin_core::pick::N]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.pick.N : Std.Usize := 256#usize

/-- [moulin_core::pick::ROWS]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.pick.ROWS : Result Std.Usize := do let i ← fips.LEN_K
                                                          i / pick.N

/-- [moulin_core::pick::MASK]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.pick.MASK : Result Std.U16 := do let i ← 1#u16 <<< 14#i32
                                                        i - 1#u16

/-- [moulin_core::pick::BUCKET]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.pick.BUCKET : Result Std.U16 := 1#u16 <<< 10#i32

/-- [moulin_core::pick::HALF]
    Source: 'moulin/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.pick.HALF : Result Std.U16 := do let i ← pick.BUCKET
                                                        i / 2#u16

/-- [moulin_core::pick::turns]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.turns_loop.body
  (a : Slice field.Fq) (iter : core.ops.range.Range Std.Usize)
  (row : Array Std.U16 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    768#usize)) (Array Std.U16 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some n =>
    let i ← n % pick.N
    let f ← Slice.index_usize a i
    let rounded ← lift.phase f
    let i1 ← n / pick.N
    let rounded1 ←
      if i1 = 1#usize
      then ok rounded
      else
        do
        let i2 ← lift (core.num.U16.wrapping_sub 0#u16 rounded)
        let i3 ← pick.MASK
        ok (i2 &&& i3)
    let a1 ← Array.update row n rounded1
    ok (cont (iter1, a1))

/-- [moulin_core::pick::turns]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.turns_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fq)
  (row : Array Std.U16 768#usize) :
  Result (Array Std.U16 768#usize)
  := do
  loop
    (fun (iter1, row1) => pick.turns_loop.body a iter1 row1)
    (iter, row)

/-- [moulin_core::pick::turns]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.turns (a : Slice field.Fq) : Result (Array Std.U16 768#usize) := do
  let row := Array.repeat 768#usize 0#u16
  let i ← 3#usize * pick.N
  pick.turns_loop { start := 0#usize, «end» := i } a row

/-- [moulin_core::pick::row]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.row_loop.body
  (a : fips.Matrix) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (entry : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some c =>
    let i1 ← pick.N * i
    let i2 ← i1 + c
    let f ← fips.Matrix.entry a i2 j
    let entry1 ← alloc.vec.Vec.push entry f
    ok (cont (iter1, entry1))

/-- [moulin_core::pick::row]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.row_loop
  (iter : core.ops.range.Range Std.Usize) (a : fips.Matrix) (i : Std.Usize)
  (j : Std.Usize) (entry : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, entry1) => pick.row_loop.body a i j iter1 entry1)
    (iter, entry)

/-- [moulin_core::pick::row]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.row
  (a : fips.Matrix) (i : Std.Usize) (j : Std.Usize) :
  Result (Array Std.U16 768#usize)
  := do
  let entry := alloc.vec.Vec.with_capacity field.Fq pick.N
  let entry1 ← pick.row_loop { start := 0#usize, «end» := pick.N } a i j entry
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut entry1)
  let s1 ← fips.inverse_ntt s
  let entry2 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref entry2
  pick.turns s2

/-- [moulin_core::pick::start]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.start (e : Std.Usize) : Result Std.Usize := do
  if e < pick.N
  then pick.N - e
  else let i ← 3#usize * pick.N
       i - e

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::new]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.OffsetTable.new_loop.body
  (a : fips.Matrix) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 768#usize))) (alloc.vec.Vec (Array Std.U16 768#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some «at» =>
    let i ← pick.ROWS
    let i1 ← «at» % i
    let i2 ← pick.ROWS
    let i3 ← «at» / i2
    let a1 ← pick.row a i1 i3
    let rows1 ← alloc.vec.Vec.push rows a1
    ok (cont (iter1, rows1))

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::new]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.OffsetTable.new_loop
  (iter : core.ops.range.Range Std.Usize) (a : fips.Matrix)
  (rows : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 768#usize))
  := do
  loop
    (fun (iter1, rows1) => pick.OffsetTable.new_loop.body a iter1 rows1)
    (iter, rows)

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::new]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.OffsetTable.new (a : fips.Matrix) : Result pick.OffsetTable := do
  let i ← pick.ROWS
  let i1 ← 2#usize * i
  let rows := alloc.vec.Vec.with_capacity (Array Std.U16 768#usize) i1
  let i2 ← pick.ROWS
  let i3 ← 2#usize * i2
  let rows1 ←
    pick.OffsetTable.new_loop { start := 0#usize, «end» := i3 } a rows
  ok { rows := rows1 }

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::added]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.OffsetTable.added_loop.body
  (self : pick.OffsetTable) (w : Slice Std.U16) (j : Std.Usize)
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let i ← Slice.index_usize w m
    let i1 ← pick.ROWS
    let i2 ← i1 * j
    let i3 ← m / pick.N
    let i4 ← i2 + i3
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) self.rows i4
    let i5 ← m % pick.N
    let i6 ← start + i5
    let i7 ← Array.index_usize a i6
    let i8 ← lift (core.num.U16.wrapping_add i i7)
    let sum1 ← alloc.vec.Vec.push sum i8
    ok (cont (iter1, sum1))

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::added]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.OffsetTable.added_loop
  (iter : core.ops.range.Range Std.Usize) (self : pick.OffsetTable)
  (w : Slice Std.U16) (j : Std.Usize) (start : Std.Usize)
  (sum : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, sum1) => pick.OffsetTable.added_loop.body self w j start iter1
      sum1)
    (iter, sum)

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::added]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.OffsetTable.added
  (self : pick.OffsetTable) (w : Slice Std.U16) (j : Std.Usize) (e : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U16)
  := do
  let start ← pick.start e
  let i ← fips.LEN_K
  let sum := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← fips.LEN_K
  pick.OffsetTable.added_loop { start := 0#usize, «end» := i1 } self w j start
    sum

/-- [moulin_core::pick::absolute]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.absolute (x : Std.U16) : Result Std.U16 := do
  let i ← x >>> 15#i32
  let below ← lift (core.num.U16.wrapping_sub 0#u16 i)
  let i1 ← lift (x ^^^ below)
  ok (core.num.U16.wrapping_sub i1 below)

/-- [moulin_core::pick::cost]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.cost (p : Std.U16) (bias : Std.I32) : Result Std.U32 := do
  let i ← pick.HALF
  let i1 ← lift (core.num.U16.wrapping_add p i)
  let i2 ← pick.BUCKET
  let i3 ← i2 - 1#u16
  let i4 ← lift (i1 &&& i3)
  let i5 ← pick.HALF
  let i6 ← lift (core.num.U16.wrapping_sub i4 i5)
  let far ← pick.absolute i6
  let i7 ← lift (IScalar.hcast .U16 bias)
  let past ← lift (core.num.U16.wrapping_add i7 far)
  let i8 ← pick.absolute past
  let i9 ← lift (core.num.U16.wrapping_add past i8)
  let i10 ← i9 >>> 1#i32
  let past1 ← lift (UScalar.cast .U32 i10)
  ok (core.num.U32.wrapping_mul past1 past1)

/-- [moulin_core::pick::row_score]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.row_score_loop.body
  (base : Slice Std.U16) (rotated : Slice Std.U16) (bias : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some n =>
    let i ← Slice.index_usize base n
    let i1 ← Slice.index_usize rotated n
    let i2 ← lift (core.num.U16.wrapping_add i i1)
    let i3 ← pick.cost i2 bias
    let sum1 ← lift (core.num.U32.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [moulin_core::pick::row_score]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.row_score_loop
  (iter : core.ops.range.Range Std.Usize) (base : Slice Std.U16)
  (rotated : Slice Std.U16) (bias : Std.I32) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => pick.row_score_loop.body base rotated bias iter1
      sum1)
    (iter, sum)

/-- [moulin_core::pick::row_score]:
    Source: 'moulin/core/src/pick.rs' -/
@[reducible]
def _root_.moulin_core.pick.row_score
  (base : Slice Std.U16) (rotated : Slice Std.U16) (bias : Std.I32) :
  Result Std.U32
  := do
  pick.row_score_loop { start := 0#usize, «end» := pick.N } base rotated bias
    0#u32

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::total]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.OffsetTable.total_loop.body
  (self : pick.OffsetTable) (base : Slice Std.U16) (bias : Std.I32)
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← pick.N * i
    let i2 ← pick.N * i
    let i3 ← i2 + pick.N
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) base { start := i1, «end» := i3 }
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) self.rows i
    let i4 ← start + pick.N
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)) a
        { start, «end» := i4 }
    let i5 ← pick.row_score s s1 bias
    let sum1 ← sum + i5
    ok (cont (iter1, sum1))

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::total]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.OffsetTable.total_loop
  (iter : core.ops.range.Range Std.Usize) (self : pick.OffsetTable)
  (base : Slice Std.U16) (bias : Std.I32) (start : Std.Usize) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => pick.OffsetTable.total_loop.body self base bias start
      iter1 sum1)
    (iter, sum)

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::total]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.OffsetTable.total
  (self : pick.OffsetTable) (base : Slice Std.U16) (e : Std.Usize)
  (bias : Std.I32) :
  Result Std.U32
  := do
  let start ← pick.start e
  let i ← pick.ROWS
  pick.OffsetTable.total_loop { start := 0#usize, «end» := i } self base bias
    start 0#u32

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::add_scores]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.OffsetTable.add_scores_loop.body
  (self : pick.OffsetTable) (bias : Std.I32)
  (base : secret.Secret (alloc.vec.Vec Std.U16))
  (iter : core.ops.range.Range Std.Usize) (scores : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scores)
  | some first =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) base
    let s := alloc.vec.Vec.deref v
    let i ← pick.OffsetTable.total self s first bias
    let scores1 ← alloc.vec.Vec.push scores i
    ok (cont (iter1, scores1))

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::add_scores]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.OffsetTable.add_scores_loop
  (iter : core.ops.range.Range Std.Usize) (self : pick.OffsetTable)
  (bias : Std.I32) (scores : alloc.vec.Vec Std.U32)
  (base : secret.Secret (alloc.vec.Vec Std.U16)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, scores1) => pick.OffsetTable.add_scores_loop.body self bias
      base iter1 scores1)
    (iter, scores)

/-- [moulin_core::pick::{moulin_core::pick::OffsetTable}::add_scores]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.OffsetTable.add_scores
  (self : pick.OffsetTable) (w : Slice Std.U16) (second : Std.Usize)
  (bias : Std.I32) (scores : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let v ← pick.OffsetTable.added self w 1#usize second
  let base ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U16.Insts.ZeroizeDefaultIsZeroes) v
  pick.OffsetTable.add_scores_loop { start := 0#usize, «end» := 512#usize }
    self bias scores base

/-- [moulin_core::pick::phases]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.phases_loop.body
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some m =>
    let (i, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) p
        m
    let i1 ← pick.MASK
    let i2 ← lift (i &&& i1)
    let p1 := index_mut_back i2
    ok (cont (iter1, p1))

/-- [moulin_core::pick::phases]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.phases_loop
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, p1) => pick.phases_loop.body iter1 p1)
    (iter, p)

/-- [moulin_core::pick::phases]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.phases
  (table : pick.OffsetTable) (w : Slice Std.U16) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← k % 512#usize
  let v ← pick.OffsetTable.added table w 0#usize i
  let s := alloc.vec.Vec.deref v
  let i1 ← k / 512#usize
  let p ← pick.OffsetTable.added table s 1#usize i1
  let i2 ← fips.LEN_K
  pick.phases_loop { start := 0#usize, «end» := i2 } p

/-- [moulin_core::pick::bucket]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.bucket (p : Std.U16) : Result Std.U8 := do
  let i ← pick.HALF
  let i1 ← lift (core.num.U16.wrapping_add p i)
  let i2 ← pick.MASK
  let i3 ← lift (i1 &&& i2)
  let i4 ← pick.BUCKET
  let i5 ← i3 / i4
  ok (UScalar.cast .U8 i5)

/-- [moulin_core::pick::scores]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.scores_loop.body
  (table : pick.OffsetTable) (w : Slice Std.U16) (bias : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (scores : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scores)
  | some second =>
    let scores1 ← pick.OffsetTable.add_scores table w second bias scores
    ok (cont (iter1, scores1))

/-- [moulin_core::pick::scores]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.scores_loop
  (iter : core.ops.range.Range Std.Usize) (table : pick.OffsetTable)
  (w : Slice Std.U16) (bias : Std.I32) (scores : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, scores1) => pick.scores_loop.body table w bias iter1 scores1)
    (iter, scores)

/-- [moulin_core::pick::scores]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.scores
  (table : pick.OffsetTable) (margin : Std.I32) (w : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len w
  let i1 ← fips.LEN_K
  massert (i = i1)
  let i2 ← pick.HALF
  let i3 ← lift (UScalar.hcast .I32 i2)
  let bias ← margin - i3
  let i4 ← pick.OFFSETS
  let scores := alloc.vec.Vec.with_capacity Std.U32 i4
  let i5 ← pick.OFFSETS
  let i6 ← i5 / 512#usize
  pick.scores_loop { start := 0#usize, «end» := i6 } table w bias scores

/-- [moulin_core::pick::next_rank]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.next_rank_loop.body
  (scores : Slice Std.U32) (floor : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (least : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done least)
  | some k =>
    let i ← Slice.index_usize scores k
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← pick.OFFSETS
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i1 * i3
    let i5 ← lift (UScalar.cast .U64 k)
    let rank ← i4 + i5
    if floor <= rank
    then
      if rank < least
      then ok (cont (iter1, rank))
      else ok (cont (iter1, least))
    else ok (cont (iter1, least))

/-- [moulin_core::pick::next_rank]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.next_rank_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice Std.U32)
  (floor : Std.U64) (least : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, least1) => pick.next_rank_loop.body scores floor iter1 least1)
    (iter, least)

/-- [moulin_core::pick::next_rank]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.next_rank
  (scores : Slice Std.U32) (floor : Std.U64) : Result Std.U64 := do
  let i := Slice.len scores
  pick.next_rank_loop { start := 0#usize, «end» := i } scores floor
    core.num.U64.MAX

/-- [moulin_core::pick::add_products]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.add_products_loop.body
  (c : Array Std.I64 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cc : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cc)
  | some k =>
    let i ← j + k
    if i < pick.N
    then
      let i1 ← Array.index_usize c j
      let i2 ← j + k
      let i3 ← Array.index_usize c i2
      let i4 ← i1 * i3
      let i5 ← Array.index_usize cc k
      let i6 ← i5 + i4
      let a ← Array.update cc k i6
      ok (cont (iter1, a))
    else
      let i1 ← Array.index_usize c j
      let i2 ← j + k
      let i3 ← i2 - pick.N
      let i4 ← Array.index_usize c i3
      let i5 ← i1 * i4
      let i6 ← Array.index_usize cc k
      let i7 ← i6 - i5
      let a ← Array.update cc k i7
      ok (cont (iter1, a))

/-- [moulin_core::pick::add_products]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.add_products_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (j : Std.Usize) (cc : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, cc1) => pick.add_products_loop.body c j iter1 cc1)
    (iter, cc)

/-- [moulin_core::pick::add_products]:
    Source: 'moulin/core/src/pick.rs' -/
@[reducible]
def _root_.moulin_core.pick.add_products
  (c : Array Std.I64 256#usize) (j : Std.Usize) (cc : Array Std.I64 256#usize)
  :
  Result (Array Std.I64 256#usize)
  := do
  pick.add_products_loop { start := 0#usize, «end» := pick.N } c j cc

/-- [moulin_core::pick::nonzero]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.nonzero_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some j =>
    let i ← Array.index_usize c j
    if i != 0#i64
    then let places1 ← alloc.vec.Vec.push places j
         ok (cont (iter1, places1))
    else ok (cont (iter1, places))

/-- [moulin_core::pick::nonzero]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.nonzero_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => pick.nonzero_loop.body c iter1 places1)
    (iter, places)

/-- [moulin_core::pick::nonzero]:
    Source: 'moulin/core/src/pick.rs' -/
@[reducible]
def _root_.moulin_core.pick.nonzero
  (c : Array Std.I64 256#usize) : Result (alloc.vec.Vec Std.Usize) := do
  pick.nonzero_loop { start := 0#usize, «end» := pick.N } c (alloc.vec.Vec.new
    Std.Usize)

/-- [moulin_core::pick::self_product]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.self_product_loop.body
  (c : Array Std.I64 256#usize) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cc : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cc)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let cc1 ← pick.add_products c i1 cc
    ok (cont (iter1, cc1))

/-- [moulin_core::pick::self_product]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.self_product_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (places : alloc.vec.Vec Std.Usize) (cc : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, cc1) => pick.self_product_loop.body c places iter1 cc1)
    (iter, cc)

/-- [moulin_core::pick::self_product]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.self_product
  (c : Array Std.I64 256#usize) : Result (Array Std.I64 256#usize) := do
  let places ← pick.nonzero c
  let cc := Array.repeat 256#usize 0#i64
  let i := alloc.vec.Vec.len places
  pick.self_product_loop { start := 0#usize, «end» := i } c places cc

/-- [moulin_core::pick::passes]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.passes_loop.body
  (cc : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize cc i
    let i2 ← Array.index_usize cc i
    let i3 ← i1 * i2
    let sum1 ← sum + i3
    ok (cont (iter1, sum1))

/-- [moulin_core::pick::passes]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.passes_loop
  (iter : core.ops.range.Range Std.Usize) (cc : Array Std.I64 256#usize)
  (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => pick.passes_loop.body cc iter1 sum1)
    (iter, sum)

/-- [moulin_core::pick::passes]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.passes (cc : Array Std.I64 256#usize) : Result Bool := do
  let i ← pick.N / 2#usize
  let sum ← pick.passes_loop { start := 1#usize, «end» := i } cc 0#i64
  ok (sum <= pick.FILTER)

/-- [moulin_core::pick::{impl core::clone::Clone for moulin_core::pick::Pick}::clone]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.Pick.Insts.CoreCloneClone.clone
  (self : pick.Pick) : Result pick.Pick := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.offset)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.w1
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.ctilde
  let a1 ← core.array.CloneArray.clone core.clone.CloneI64 self.c
  let a2 ← core.array.CloneArray.clone core.clone.CloneI64 self.cc
  ok { offset := i, w1 := v, ctilde := a, c := a1, cc := a2 }

/-- Trait implementation: [moulin_core::pick::{impl core::clone::Clone for moulin_core::pick::Pick}]
    Source: 'moulin/core/src/pick.rs' -/
@[reducible]
def _root_.moulin_core.pick.Pick.Insts.CoreCloneClone : core.clone.Clone pick.Pick := {
  clone := pick.Pick.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::pick::{impl core::marker::StructuralPartialEq for moulin_core::pick::Pick}]
    Source: 'moulin/core/src/pick.rs' -/
@[reducible]
def _root_.moulin_core.pick.Pick.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pick.Pick := {
}

/-- [moulin_core::pick::{impl core::cmp::PartialEq<moulin_core::pick::Pick> for moulin_core::pick::Pick}::eq]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.Pick.Insts.CoreCmpPartialEqPick.eq
  (self : pick.Pick) (other : pick.Pick) : Result Bool := do
  if self.offset = other.offset
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.w1
        other.w1
    if b
    then
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.ctilde
          other.ctilde
      if b1
      then
        let b2 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 
            self.c other.c
        if b2
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 
            self.cc other.cc
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_core::pick::{impl core::cmp::PartialEq<moulin_core::pick::Pick> for moulin_core::pick::Pick}]
    Source: 'moulin/core/src/pick.rs' -/
@[reducible]
impl_def pick.Pick.Insts.CoreCmpPartialEqPick : core.cmp.PartialEq pick.Pick
  pick.Pick := {
  eq := pick.Pick.Insts.CoreCmpPartialEqPick.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pick.Pick.Insts.CoreCmpPartialEqPick
}

/-- [moulin_core::pick::{impl core::cmp::Eq for moulin_core::pick::Pick}::assert_fields_are_eq]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.Pick.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pick.Pick) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::pick::{impl core::cmp::Eq for moulin_core::pick::Pick}]
    Source: 'moulin/core/src/pick.rs' -/
@[reducible]
def _root_.moulin_core.pick.Pick.Insts.CoreCmpEq : core.cmp.Eq pick.Pick := {
  partialEqInst := pick.Pick.Insts.CoreCmpPartialEqPick
  assert_fields_are_eq := pick.Pick.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::pick::{moulin_core::pick::Pick}::offset]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.Pick.impl.offset
  (self : pick.Pick) : Result (alloc.vec.Vec Std.I64) := do
  let i ← fips.LEN_L
  let y ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let i1 ← self.offset % 512#usize
  let i2 ← if i1 < pick.N
           then ok 1#i64
           else ok (-1)#i64
  let i3 ← self.offset % pick.N
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) y
      i3
  let y1 := index_mut_back i2
  let i4 ← self.offset / 512#usize
  let i5 ← pick.N + i4
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) y1
      i5
  ok (index_mut_back1 1#i64)

/-- [moulin_core::pick::buckets]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.buckets_loop.body
  (p : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some m =>
    let i ← Slice.index_usize p m
    let i1 ← pick.bucket i
    let w11 ← alloc.vec.Vec.push w1 i1
    ok (cont (iter1, w11))

/-- [moulin_core::pick::buckets]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.buckets_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U16)
  (w1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w11) => pick.buckets_loop.body p iter1 w11)
    (iter, w1)

/-- [moulin_core::pick::buckets]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.buckets (p : Slice Std.U16) : Result (alloc.vec.Vec Std.U8) := do
  let i ← fips.LEN_K
  let w1 := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← fips.LEN_K
  pick.buckets_loop { start := 0#usize, «end» := i1 } p w1

/-- [moulin_core::pick::widened]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.widened_loop.body
  (w1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (wide : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some m =>
    let i ← Slice.index_usize w1 m
    let i1 ← lift (UScalar.hcast .I64 i)
    let wide1 ← alloc.vec.Vec.push wide i1
    ok (cont (iter1, wide1))

/-- [moulin_core::pick::widened]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.widened_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.U8)
  (wide : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, wide1) => pick.widened_loop.body w1 iter1 wide1)
    (iter, wide)

/-- [moulin_core::pick::widened]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.widened (w1 : Slice Std.U8) : Result (alloc.vec.Vec Std.I64) := do
  let i := Slice.len w1
  let wide := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 := Slice.len w1
  pick.widened_loop { start := 0#usize, «end» := i1 } w1 wide

/-- [moulin_core::pick::pick_at]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.pick_at
  (table : pick.OffsetTable) (mu : Array Std.U8 64#usize) (w : Slice Std.U16)
  (offset : Std.Usize) :
  Result (Option pick.Pick)
  := do
  let v ← pick.phases table w offset
  let s := alloc.vec.Vec.deref v
  let w1 ← pick.buckets s
  let s1 := alloc.vec.Vec.deref w1
  let v1 ← pick.widened s1
  let s2 := alloc.vec.Vec.deref v1
  let ctilde ← fips.ctilde mu s2
  let c ← fips.ball ctilde
  let cc ← pick.self_product c
  let b ← pick.passes cc
  if b
  then ok (some { offset, w1, ctilde, c, cc })
  else ok none

/-- [moulin_core::pick::pick]: loop body 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pick.pick_loop.body
  (table : pick.OffsetTable) (mu : Array Std.U8 64#usize) (w : Slice Std.U16)
  (scores : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (floor : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) (Option
    pick.Pick))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some _ =>
    let s := alloc.vec.Vec.deref scores
    let rank ← pick.next_rank s floor
    let i ← pick.OFFSETS
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← rank % i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let o1 ← pick.pick_at table mu w i3
    match o1 with
    | none => let floor1 ← rank + 1#u64
              ok (cont (iter1, floor1))
    | some _ => ok (done o1)

/-- [moulin_core::pick::pick]: loop 0:
    Source: 'moulin/core/src/pick.rs' -/
@[rust_loop]
def _root_.moulin_core.pick.pick_loop
  (iter : core.ops.range.Range Std.Usize) (table : pick.OffsetTable)
  (mu : Array Std.U8 64#usize) (w : Slice Std.U16)
  (scores : alloc.vec.Vec Std.U32) (floor : Std.U64) :
  Result (Option pick.Pick)
  := do
  loop
    (fun (iter1, floor1) => pick.pick_loop.body table mu w scores iter1 floor1)
    (iter, floor)

/-- [moulin_core::pick::pick]:
    Source: 'moulin/core/src/pick.rs' -/
def _root_.moulin_core.pick.pick
  (table : pick.OffsetTable) (margin : Std.I32) (mu : Array Std.U8 64#usize)
  (w : Slice Std.U16) :
  Result (Option pick.Pick)
  := do
  let scores ← pick.scores table margin w
  pick.pick_loop { start := 0#usize, «end» := pick.RANKED } table mu w scores
    0#u64

end moulin_core
