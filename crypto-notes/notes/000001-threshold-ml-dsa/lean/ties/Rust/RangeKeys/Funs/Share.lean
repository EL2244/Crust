-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Shape
import Rust.RangeKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::share::add_values]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.add_values_loop.body
  (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some k =>
    let i ← Slice.index_usize a k
    let i1 ← Slice.index_usize b k
    let i2 ← mldsa.ring.add i i1
    let s ← Slice.update a k i2
    ok (cont (iter1, s))

/-- [range_keys::share::add_values]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.add_values_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => share.add_values_loop.body b iter1 a1)
    (iter, a)

/-- [range_keys::share::add_values]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.add_values
  (a : Slice Std.U32) (b : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len a
  share.add_values_loop { start := 0#usize, «end» := i } a b

/-- [range_keys::share::add_scaled]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.add_scaled_loop.body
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

/-- [range_keys::share::add_scaled]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (row : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => share.add_scaled_loop.body row weight iter1 sum1)
    (iter, sum)

/-- [range_keys::share::add_scaled]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.add_scaled
  (sum : Slice Std.U64) (row : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len sum
  share.add_scaled_loop { start := 0#usize, «end» := i } sum row weight

/-- [range_keys::share::blend]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.blend_loop0.body
  (rows : Slice (alloc.vec.Vec Std.U32)) (weights : Slice Std.U32)
  («at» : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let v ← Slice.index_usize rows j
    let i ← «at» + n
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := «at», «end» := i }
    let i1 ← Slice.index_usize weights j
    let s2 ← share.add_scaled s s1 i1
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1))

/-- [range_keys::share::blend]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.blend_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (weights : Slice Std.U32)
  («at» : Std.Usize) (n : Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => share.blend_loop0.body rows weights «at» n iter1
      sum1)
    (iter, sum)

/-- [range_keys::share::blend]: loop body 1:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.blend_loop1.body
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
    let i1 ← mldsa.ring.reduce i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [range_keys::share::blend]: loop 1:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.blend_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => share.blend_loop1.body sum iter1 out1)
    (iter, out)

/-- [range_keys::share::blend]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.blend
  (rows : Slice (alloc.vec.Vec Std.U32)) (weights : Slice Std.U32)
  («at» : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 n
  let i := Slice.len weights
  let sum1 ←
    share.blend_loop0 { start := 0#usize, «end» := i } rows weights «at» n sum
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  let out1 ← share.blend_loop1 { start := 0#usize, «end» := n } sum1 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) sum1
  ok out1

/-- [range_keys::share::inverse]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.inverse_loop.body
  (result : Std.U32) (base : Std.U32) (e : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if e > 0#u32
  then
    let i ← e % 2#u32
    let result1 ← if i = 1#u32
                  then mldsa.ring.mul result base
                  else ok result
    let base1 ← mldsa.ring.mul base base
    let e1 ← e / 2#u32
    ok (cont (result1, base1, e1))
  else ok (done result)

/-- [range_keys::share::inverse]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.inverse_loop
  (result : Std.U32) (base : Std.U32) (e : Std.U32) : Result Std.U32 := do
  loop
    (fun (result1, base1, e1) => share.inverse_loop.body result1 base1 e1)
    (result, base, e)

/-- [range_keys::share::inverse]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.inverse (x : Std.U32) : Result Std.U32 := do
  let e ← mldsa.ring.Q - 2#u32
  share.inverse_loop 1#u32 x e

/-- [range_keys::share::weight]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.weight_loop.body
  (points : Slice Std.U32) (j : Std.Usize) («at» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some k =>
    if k != j
    then
      let i ← Slice.index_usize points k
      let i1 ← mldsa.ring.sub «at» i
      let above1 ← mldsa.ring.mul above i1
      let i2 ← Slice.index_usize points j
      let i3 ← Slice.index_usize points k
      let i4 ← mldsa.ring.sub i2 i3
      let below1 ← mldsa.ring.mul below i4
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [range_keys::share::weight]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.weight_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (j : Std.Usize) («at» : Std.U32) (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => share.weight_loop.body points j «at» iter1
      above1 below1)
    (iter, above, below)

/-- [range_keys::share::weight]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.weight
  (points : Slice Std.U32) (j : Std.Usize) («at» : Std.U32) :
  Result Std.U32
  := do
  let i := Slice.len points
  let (above, below) ←
    share.weight_loop { start := 0#usize, «end» := i } points j «at» 1#u32
      1#u32
  let i1 ← share.inverse below
  mldsa.ring.mul above i1

/-- [range_keys::share::lagrange]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.lagrange_loop.body
  (points : Slice Std.U32) («at» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let i ← share.weight points j «at»
    let weights1 ← alloc.vec.Vec.push weights i
    ok (cont (iter1, weights1))

/-- [range_keys::share::lagrange]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  («at» : Std.U32) (weights : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, weights1) => share.lagrange_loop.body points «at» iter1
      weights1)
    (iter, weights)

/-- [range_keys::share::lagrange]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.lagrange
  (points : Slice Std.U32) («at» : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  share.lagrange_loop { start := 0#usize, «end» := i } points «at»
    (alloc.vec.Vec.new Std.U32)

/-- [range_keys::share::weight_count]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.weight_count
  (repeats : Std.Usize) (lots : Std.Usize) : Result Std.Usize := do
  let i ← shape.LOT
  let i1 ← i + lots
  repeats * i1

/-- [range_keys::share::reduce_wide]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.reduce_wide (x : Std.U64) : Result Std.U32 := do
  let i ← x >>> 32#i32
  let i1 ← lift (core.num.U64.wrapping_mul i 4193792#u64)
  let i2 ← lift (x &&& 4294967295#u64)
  let i3 ← lift (core.num.U64.wrapping_add i1 i2)
  mldsa.ring.reduce i3

/-- [range_keys::share::inner]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.inner_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Slice.index_usize a k
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← Slice.index_usize b k
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.U64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [range_keys::share::inner]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.inner_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => share.inner_loop.body a b iter1 sum1)
    (iter, sum)

/-- [range_keys::share::inner]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.inner (a : Slice Std.U32) (b : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len a
  let sum ← share.inner_loop { start := 0#usize, «end» := i } a b 0#u64
  share.reduce_wide sum

/-- [range_keys::share::score]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.score_loop.body
  (values : Slice Std.U32) (lots : Slice Std.Usize) («from» : Std.Usize)
  (weights : Slice Std.U32) (base : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (total : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some j =>
    let i ← Slice.index_usize lots j
    let i1 ← shape.LOT
    let «at» ← i1 * i
    let i2 ← «at» + «from»
    let i3 ← shape.LOT
    let i4 ← «at» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i2, «end» := i4 }
    let i5 ← base + «from»
    let i6 ← shape.LOT
    let i7 ← base + i6
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) weights { start := i5, «end» := i7 }
    let part ← share.inner s s1
    let i8 ← shape.LOT
    let i9 ← base + i8
    let i10 ← i9 + j
    let i11 ← Slice.index_usize weights i10
    let i12 ← mldsa.ring.mul i11 part
    let total1 ← mldsa.ring.add total i12
    ok (cont (iter1, total1))

/-- [range_keys::share::score]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.score_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (lots : Slice Std.Usize) («from» : Std.Usize) (weights : Slice Std.U32)
  (base : Std.Usize) (total : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, total1) => share.score_loop.body values lots «from» weights
      base iter1 total1)
    (iter, total)

/-- [range_keys::share::score]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.score
  (values : Slice Std.U32) (lots : Slice Std.Usize) («from» : Std.Usize)
  (weights : Slice Std.U32) (r : Std.Usize) :
  Result Std.U32
  := do
  let i := Slice.len lots
  let i1 ← shape.LOT
  let i2 ← i1 + i
  let base ← r * i2
  let i3 := Slice.len lots
  share.score_loop { start := 0#usize, «end» := i3 } values lots «from» weights
    base 0#u32

/-- [range_keys::share::every]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.every_loop.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some a => let all1 ← alloc.vec.Vec.push all a
              ok (cont (iter1, all1))

/-- [range_keys::share::every]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.every_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => share.every_loop.body iter1 all1)
    (iter, all)

/-- [range_keys::share::every]:
    Source: 'range-keys/src/share.rs' -/
@[reducible]
def _root_.range_keys.share.every (n : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  share.every_loop { start := 0#usize, «end» := n } (alloc.vec.Vec.new
    Std.Usize)

/-- [range_keys::share::sub_values]: loop body 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop_body]
def _root_.range_keys.share.sub_values_loop.body
  (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some k =>
    let i ← Slice.index_usize a k
    let i1 ← Slice.index_usize b k
    let i2 ← mldsa.ring.sub i i1
    let s ← Slice.update a k i2
    ok (cont (iter1, s))

/-- [range_keys::share::sub_values]: loop 0:
    Source: 'range-keys/src/share.rs' -/
@[rust_loop]
def _root_.range_keys.share.sub_values_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => share.sub_values_loop.body b iter1 a1)
    (iter, a)

/-- [range_keys::share::sub_values]:
    Source: 'range-keys/src/share.rs' -/
def _root_.range_keys.share.sub_values
  (a : Slice Std.U32) (b : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len a
  share.sub_values_loop { start := 0#usize, «end» := i } a b

end range_keys
