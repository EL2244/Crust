-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Extension
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.Poly
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::check::FOLD_VALUES]
    Source: 'gyre/src/check.rs' -/
@[global_simps, irreducible] def _root_.gyre.check.FOLD_VALUES : Std.Usize := 480#usize

/-- [gyre::check::LAST_VALUES]
    Source: 'gyre/src/check.rs' -/
@[global_simps, irreducible] def _root_.gyre.check.LAST_VALUES : Std.Usize := 32#usize

/-- [gyre::check::END_VALUES]
    Source: 'gyre/src/check.rs' -/
@[global_simps, irreducible] def _root_.gyre.check.END_VALUES : Std.Usize := 48#usize

/-- [gyre::check::CHECK_VALUES]
    Source: 'gyre/src/check.rs' -/
@[global_simps, irreducible]
def _root_.gyre.check.CHECK_VALUES : Result Std.Usize := do
  let i ← 6#usize * check.FOLD_VALUES
  i + 64#usize

/-- [gyre::check::LAST_AT]
    Source: 'gyre/src/check.rs' -/
@[global_simps, irreducible]
def _root_.gyre.check.LAST_AT : Result Std.Usize := 6#usize * check.FOLD_VALUES

/-- [gyre::check::{gyre::check::Claims}::with_room]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Claims.with_room (n : Std.Usize) : Result check.Claims := do
  let i ← n + 16#usize
  let s ← field.Shares.with_room i
  let i1 ← n + 16#usize
  let s1 ← field.Shares.with_room i1
  let i2 ← n + 16#usize
  let s2 ← field.Shares.with_room i2
  ok { x := s, y := s1, z := s2 }

/-- [gyre::check::{gyre::check::Claims}::add]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.Claims.add_loop0.body
  (opened : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (s1 : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize opened i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s1 i
    let i4 ← mldsa.ring.add i2 i3
    let v ← alloc.vec.Vec.push s i4
    ok (cont (iter1, v, s1))

/-- [gyre::check::{gyre::check::Claims}::add]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.Claims.add_loop0
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (s1 : field.Shares) (opened : Slice Std.U32) («at» : Std.Usize) :
  Result field.Shares
  := do
  loop
    (fun (iter1, s2, s3) => check.Claims.add_loop0.body opened «at» iter1 s2
      s3)
    (iter, s, s1)

/-- [gyre::check::{gyre::check::Claims}::add]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.Claims.add_loop1.body
  (v : alloc.vec.Vec Std.U32) (opened : Slice Std.U32) («at» : Std.Usize)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32) (s : field.Shares)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × field.Shares) ((alloc.vec.Vec Std.U32)
    × (alloc.vec.Vec Std.U32) × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, s))
  | some i =>
    let v3 ← alloc.vec.Vec.push v1 0#u32
    let v4 ← alloc.vec.Vec.push v2 0#u32
    let i1 ← «at» + n
    let i2 ← i1 + i
    let i3 ← Slice.index_usize opened i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i5 ← mldsa.ring.sub i3 i4
    let v5 ← alloc.vec.Vec.push s i5
    ok (cont (iter1, v3, v4, v5))

/-- [gyre::check::{gyre::check::Claims}::add]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.Claims.add_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (s : field.Shares) (v2 : alloc.vec.Vec Std.U32)
  (opened : Slice Std.U32) («at» : Std.Usize) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × field.Shares)
  := do
  loop
    (fun (iter1, v3, v4, s1) => check.Claims.add_loop1.body v2 opened «at» n
      iter1 v3 v4 s1)
    (iter, v, v1, s)

/-- [gyre::check::{gyre::check::Claims}::add]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Claims.add
  (self : check.Claims) (round : circuit.Round) (opened : Slice Std.U32)
  («at» : Std.Usize) :
  Result check.Claims
  := do
  let v := round.x
  let n := alloc.vec.Vec.len v
  let v1 := self.x
  let s := alloc.vec.Vec.deref v
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v1 s
  let v3 := self.y
  let v4 := round.y
  let s1 := alloc.vec.Vec.deref v4
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v3 s1
  let s2 ←
    check.Claims.add_loop0 { start := 0#usize, «end» := n } self.z round.l
      opened «at»
  let i := alloc.vec.Vec.len round.plain
  let (v6, v7, s3) ←
    check.Claims.add_loop1 { start := 0#usize, «end» := i } v2 v5 s2
      round.plain opened «at» n
  ok { x := v6, y := v7, z := s3 }

/-- [gyre::check::{impl core::ops::drop::Drop for gyre::check::Check}::drop]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Check.Insts.CoreOpsDropDrop.drop
  (self : check.Check) : Result check.Check := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      16#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      16#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.y
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.z
  ok { self with x := v, y := v1, z := a }

/-- Trait implementation: [gyre::check::{impl core::ops::drop::Drop for gyre::check::Check}]
    Source: 'gyre/src/check.rs' -/
@[reducible]
def _root_.gyre.check.Check.Insts.CoreOpsDropDrop : core.ops.drop.Drop check.Check := {
  drop := check.Check.Insts.CoreOpsDropDrop.drop
}

/-- [gyre::check::extension]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.extension_loop.body
  (points : Array Std.U32 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 16#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    16#usize) 15#usize)) (Array (Array Std.U32 16#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let (a, index_mut_back) ← Array.index_mut_usize out u
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let s1 ← lift (Array.to_slice points)
    let i ← lift (UScalar.cast .U32 u)
    let i1 ← 16#u32 + i
    let v ← poly.weights s1 i1
    let s2 := alloc.vec.Vec.deref v
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let a1 := to_slice_mut_back s3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [gyre::check::extension]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.extension_loop
  (iter : core.ops.range.Range Std.Usize) (points : Array Std.U32 16#usize)
  (out : Array (Array Std.U32 16#usize) 15#usize) :
  Result (Array (Array Std.U32 16#usize) 15#usize)
  := do
  loop
    (fun (iter1, out1) => check.extension_loop.body points iter1 out1)
    (iter, out)

/-- [gyre::check::extension]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.extension : Result (Array (Array Std.U32 16#usize) 15#usize) := do
  let a := Array.repeat 16#usize 0#u32
  let out := Array.repeat 15#usize a
  check.extension_loop { start := 0#usize, «end» := 15#usize }
    (Array.make 16#usize [
      0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32,
      10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32
      ]) out

/-- [gyre::check::weights_at]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.weights_at_loop0.body
  (r : Array Std.U32 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 16#usize))
  (before : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 16#usize)) × (Array Std.U32 16#usize)) (alloc.vec.Vec (Array
    Std.U32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ← alloc.vec.Vec.push out before
    let i ← lift (UScalar.cast .U32 j)
    let a ← extension.constant i
    let a1 ← extension.minus r a
    let before1 ← extension.times before a1
    ok (cont (iter1, out1, before1))

/-- [gyre::check::weights_at]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.weights_at_loop0
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U32 16#usize)
  (out : alloc.vec.Vec (Array Std.U32 16#usize))
  (before : Array Std.U32 16#usize) :
  Result (alloc.vec.Vec (Array Std.U32 16#usize))
  := do
  loop
    (fun (iter1, out1, before1) => check.weights_at_loop0.body r iter1 out1
      before1)
    (iter, out, before)

/-- [gyre::check::weights_at]: loop body 2:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.weights_at_loop1_loop0.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some i =>
    if i != j
    then
      let i1 ← lift (UScalar.cast .U32 j)
      let i2 ← lift (UScalar.cast .U32 i)
      let i3 ← mldsa.ring.sub i1 i2
      let below1 ← mldsa.ring.mul below i3
      ok (cont (iter1, below1))
    else ok (cont (iter1, below))

/-- [gyre::check::weights_at]: loop 2:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.weights_at_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (below : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, below1) => check.weights_at_loop1_loop0.body j iter1 below1)
    (iter, below)

/-- [gyre::check::weights_at]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.weights_at_loop1.body
  (r : Array Std.U32 16#usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 16#usize))
  (after : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 16#usize)) × (Array Std.U32 16#usize)) (alloc.vec.Vec (Array
    Std.U32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← count - 1#usize
    let j ← i - k
    let below ←
      check.weights_at_loop1_loop0 { start := 0#usize, «end» := count } j 1#u32
    let i1 ← field.inverse below
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) out j
    let a1 ← extension.times a after
    let a2 ← extension.scaled i1 a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 16#usize)) out j
    let i2 ← lift (UScalar.cast .U32 j)
    let a3 ← extension.constant i2
    let a4 ← extension.minus r a3
    let after1 ← extension.times after a4
    let out1 := index_mut_back a2
    ok (cont (iter1, out1, after1))

/-- [gyre::check::weights_at]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.weights_at_loop1
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U32 16#usize)
  (count : Std.Usize) (out : alloc.vec.Vec (Array Std.U32 16#usize))
  (after : Array Std.U32 16#usize) :
  Result (alloc.vec.Vec (Array Std.U32 16#usize))
  := do
  loop
    (fun (iter1, out1, after1) => check.weights_at_loop1.body r count iter1
      out1 after1)
    (iter, out, after)

/-- [gyre::check::weights_at]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.weights_at
  (r : Array Std.U32 16#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 16#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 16#usize) count
  let before ← extension.constant 1#u32
  let out1 ←
    check.weights_at_loop0 { start := 0#usize, «end» := count } r out before
  let after ← extension.constant 1#u32
  check.weights_at_loop1 { start := 0#usize, «end» := count } r count out1
    after

/-- [gyre::check::weigh]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.weigh_loop.body
  (weights : Slice (Array Std.U32 16#usize)) (v : Slice Std.U32)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← «at» + j
    let i1 ← Slice.index_usize v i
    let a ← Slice.index_usize weights j
    let sum1 ← extension.gather sum i1 a
    ok (cont (iter1, sum1))

/-- [gyre::check::weigh]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.weigh_loop
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.U32 16#usize)) (v : Slice Std.U32)
  («at» : Std.Usize) (sum : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => check.weigh_loop.body weights v «at» iter1 sum1)
    (iter, sum)

/-- [gyre::check::weigh]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.weigh
  (weights : Slice (Array Std.U32 16#usize)) (v : Slice Std.U32)
  («at» : Std.Usize) :
  Result (Array Std.U32 16#usize)
  := do
  let sum := Array.repeat 16#usize 0#u64
  let sum1 ←
    check.weigh_loop { start := 0#usize, «end» := 16#usize } weights v «at» sum
  extension.settle sum1

/-- [gyre::check::extend]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.extend_loop0_loop0.body
  (table : Array (Array Std.U32 16#usize) 15#usize) (v : Slice Std.U32)
  («at» : Std.Usize) (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ← Array.index_usize table u
    let i ← Array.index_usize a j
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← «at» + j
    let i3 ← Slice.index_usize v i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i1 i4)
    let sum1 ← lift (core.num.U64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [gyre::check::extend]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.extend_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (table : Array (Array Std.U32 16#usize) 15#usize) (v : Slice Std.U32)
  («at» : Std.Usize) (u : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => check.extend_loop0_loop0.body table v «at» u iter1
      sum1)
    (iter, sum)

/-- [gyre::check::extend]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.extend_loop0.body
  (table : Array (Array Std.U32 16#usize) 15#usize) (v : Slice Std.U32)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    31#usize)) (Array Std.U32 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let sum ←
      check.extend_loop0_loop0 { start := 0#usize, «end» := 16#usize } table v
        «at» u 0#u64
    let i ← mldsa.ring.reduce sum
    let i1 ← 16#usize + u
    let a ← Array.update out i1 i
    ok (cont (iter1, a))

/-- [gyre::check::extend]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.extend_loop0
  (iter : core.ops.range.Range Std.Usize)
  (table : Array (Array Std.U32 16#usize) 15#usize) (v : Slice Std.U32)
  («at» : Std.Usize) (out : Array Std.U32 31#usize) :
  Result (Array Std.U32 31#usize)
  := do
  loop
    (fun (iter1, out1) => check.extend_loop0.body table v «at» iter1 out1)
    (iter, out)

/-- [gyre::check::extend]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.extend
  (table : Array (Array Std.U32 16#usize) 15#usize) (v : Slice Std.U32)
  («at» : Std.Usize) :
  Result (Array Std.U32 31#usize)
  := do
  let out := Array.repeat 31#usize 0#u32
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) out
      { «end» := 16#usize }
  let i ← «at» + 16#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) v { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  let out1 := index_mut_back s2
  check.extend_loop0 { start := 0#usize, «end» := 15#usize } table v «at» out1

/-- [gyre::check::extend_wide]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.extend_wide_loop.body
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (v : Slice (Array Std.U32 16#usize)) («at» : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← «at» + j
    let i1 := Slice.len v
    if i < i1
    then
      let i2 ← u - 16#usize
      let a ← Array.index_usize table i2
      let i3 ← Array.index_usize a j
      let i4 ← «at» + j
      let a1 ← Slice.index_usize v i4
      let sum1 ← extension.gather sum i3 a1
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [gyre::check::extend_wide]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.extend_wide_loop
  (iter : core.ops.range.Range Std.Usize)
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (v : Slice (Array Std.U32 16#usize)) («at» : Std.Usize) (u : Std.Usize)
  (sum : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => check.extend_wide_loop.body table v «at» u iter1
      sum1)
    (iter, sum)

/-- [gyre::check::extend_wide]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.extend_wide
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (v : Slice (Array Std.U32 16#usize)) («at» : Std.Usize) (u : Std.Usize) :
  Result (Array Std.U32 16#usize)
  := do
  if u < 16#usize
  then
    let i ← «at» + u
    let i1 := Slice.len v
    if i < i1
    then let i2 ← «at» + u
         Slice.index_usize v i2
    else ok extension.ZERO
  else
    let sum := Array.repeat 16#usize 0#u64
    let sum1 ←
      check.extend_wide_loop { start := 0#usize, «end» := 16#usize } table v
        «at» u sum
    extension.settle sum1

/-- [gyre::check::fill]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.fill_loop.body
  (v : field.Shares) :
  Result (ControlFlow field.Shares (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len v
  let i1 ← i % 16#usize
  if i1 != 0#usize
  then let v1 ← alloc.vec.Vec.push v 0#u32
       ok (cont v1)
  else ok (done v)

/-- [gyre::check::fill]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.fill_loop (v : field.Shares) : Result (alloc.vec.Vec Std.U32) := do
  loop
    (fun v1 => check.fill_loop.body v1)
    v

/-- [gyre::check::fill]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.fill (v : field.Shares) : Result field.Shares := do
  let v1 ← check.fill_loop v
  ok v1

/-- [gyre::check::first_sums]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.first_sums_loop0_loop0.body
  (outer : Slice (Array Std.U32 16#usize)) (s : Std.Usize)
  (x : Array Std.U32 31#usize) (y : Array Std.U32 31#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 30#usize)) (Array (Array Std.U64 16#usize) 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some u =>
    let (a, index_mut_back) ← Array.index_mut_usize sums u
    let i ← u + 1#usize
    let i1 ← Array.index_usize x i
    let i2 ← u + 1#usize
    let i3 ← Array.index_usize y i2
    let i4 ← mldsa.ring.mul i1 i3
    let a1 ← Slice.index_usize outer s
    let a2 ← extension.gather a i4 a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [gyre::check::first_sums]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.first_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (outer : Slice (Array Std.U32 16#usize))
  (sums : Array (Array Std.U64 16#usize) 30#usize) (s : Std.Usize)
  (x : Array Std.U32 31#usize) (y : Array Std.U32 31#usize) :
  Result (Array (Array Std.U64 16#usize) 30#usize)
  := do
  loop
    (fun (iter1, sums1) => check.first_sums_loop0_loop0.body outer s x y iter1
      sums1)
    (iter, sums)

/-- [gyre::check::first_sums]: loop body 3:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.first_sums_loop0_loop1_loop0.body
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 30#usize)) (Array (Array Std.U64 16#usize) 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let a ← Array.index_usize sums u
    let i1 ← Array.index_usize a i
    let i2 ← mldsa.ring.reduce i1
    let (a1, index_mut_back) ← Array.index_mut_usize sums u
    let i3 ← lift (UScalar.cast .U64 i2)
    let a2 ← Array.update a1 i i3
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [gyre::check::first_sums]: loop 3:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.first_sums_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize) (u : Std.Usize) :
  Result (Array (Array Std.U64 16#usize) 30#usize)
  := do
  loop
    (fun (iter1, sums1) => check.first_sums_loop0_loop1_loop0.body u iter1
      sums1)
    (iter, sums)

/-- [gyre::check::first_sums]: loop body 2:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.first_sums_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 30#usize)) (Array (Array Std.U64 16#usize) 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some u =>
    let sums1 ←
      check.first_sums_loop0_loop1_loop0
        { start := 0#usize, «end» := 16#usize } sums u
    ok (cont (iter1, sums1))

/-- [gyre::check::first_sums]: loop 2:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.first_sums_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize) :
  Result (Array (Array Std.U64 16#usize) 30#usize)
  := do
  loop
    (fun (iter1, sums1) => check.first_sums_loop0_loop1.body iter1 sums1)
    (iter, sums)

/-- [gyre::check::first_sums]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.first_sums_loop0.body
  (claims : check.Claims) (outer : Slice (Array Std.U32 16#usize))
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 30#usize)) (Array (Array Std.U64 16#usize) 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let v := claims.x
    let s1 := alloc.vec.Vec.deref v
    let i ← 16#usize * s
    let x ← check.extend table s1 i
    let v1 := claims.y
    let s2 := alloc.vec.Vec.deref v1
    let i1 ← 16#usize * s
    let y ← check.extend table s2 i1
    let sums1 ←
      check.first_sums_loop0_loop0 { start := 0#usize, «end» := 30#usize }
        outer sums s x y
    let i2 ← s % 32#usize
    if i2 = 31#usize
    then
      let sums2 ←
        check.first_sums_loop0_loop1 { start := 0#usize, «end» := 30#usize }
          sums1
      ok (cont (iter1, sums2))
    else ok (cont (iter1, sums1))

/-- [gyre::check::first_sums]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.first_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (claims : check.Claims)
  (outer : Slice (Array Std.U32 16#usize))
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize) :
  Result (Array (Array Std.U64 16#usize) 30#usize)
  := do
  loop
    (fun (iter1, sums1) => check.first_sums_loop0.body claims outer table iter1
      sums1)
    (iter, sums)

/-- [gyre::check::first_sums]: loop body 4:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.first_sums_loop1.body
  (sums : Array (Array Std.U64 16#usize) 30#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 16#usize) 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    16#usize) 30#usize)) (Array (Array Std.U32 16#usize) 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let a ← Array.index_usize sums u
    let a1 ← extension.settle a
    let a2 ← Array.update out u a1
    ok (cont (iter1, a2))

/-- [gyre::check::first_sums]: loop 4:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.first_sums_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 16#usize) 30#usize)
  (out : Array (Array Std.U32 16#usize) 30#usize) :
  Result (Array (Array Std.U32 16#usize) 30#usize)
  := do
  loop
    (fun (iter1, out1) => check.first_sums_loop1.body sums iter1 out1)
    (iter, out)

/-- [gyre::check::first_sums]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.first_sums
  (claims : check.Claims) (outer : Slice (Array Std.U32 16#usize)) :
  Result (Array (Array Std.U32 16#usize) 30#usize)
  := do
  let table ← check.extension
  let a := Array.repeat 16#usize 0#u64
  let sums := Array.repeat 30#usize a
  let i := Slice.len outer
  let sums1 ←
    check.first_sums_loop0 { start := 0#usize, «end» := i } claims outer table
      sums
  let out := Array.repeat 30#usize extension.ZERO
  let out1 ←
    check.first_sums_loop1 { start := 0#usize, «end» := 30#usize } sums1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) sums1
  ok out1

/-- [gyre::check::later_sums]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.later_sums_loop0_loop0.body
  (x : Slice (Array Std.U32 16#usize)) (y : Slice (Array Std.U32 16#usize))
  (table : Array (Array Std.U32 16#usize) 15#usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 16#usize) 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    16#usize) 30#usize)) (Array (Array Std.U32 16#usize) 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i ← 16#usize * s
    let i1 ← u + 1#usize
    let a ← check.extend_wide table x i i1
    let i2 ← 16#usize * s
    let i3 ← u + 1#usize
    let a1 ← check.extend_wide table y i2 i3
    let term ← extension.times a a1
    let a2 ← Array.index_usize out u
    let a3 ← extension.plus a2 term
    let a4 ← Array.update out u a3
    ok (cont (iter1, a4))

/-- [gyre::check::later_sums]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.later_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 16#usize))
  (y : Slice (Array Std.U32 16#usize))
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (out : Array (Array Std.U32 16#usize) 30#usize) (s : Std.Usize) :
  Result (Array (Array Std.U32 16#usize) 30#usize)
  := do
  loop
    (fun (iter1, out1) => check.later_sums_loop0_loop0.body x y table s iter1
      out1)
    (iter, out)

/-- [gyre::check::later_sums]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.later_sums_loop0.body
  (x : Slice (Array Std.U32 16#usize)) (y : Slice (Array Std.U32 16#usize))
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 16#usize) 30#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    16#usize) 30#usize)) (Array (Array Std.U32 16#usize) 30#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let out1 ←
      check.later_sums_loop0_loop0 { start := 0#usize, «end» := 30#usize } x y
        table out s
    ok (cont (iter1, out1))

/-- [gyre::check::later_sums]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.later_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 16#usize))
  (y : Slice (Array Std.U32 16#usize))
  (table : Array (Array Std.U32 16#usize) 15#usize)
  (out : Array (Array Std.U32 16#usize) 30#usize) :
  Result (Array (Array Std.U32 16#usize) 30#usize)
  := do
  loop
    (fun (iter1, out1) => check.later_sums_loop0.body x y table iter1 out1)
    (iter, out)

/-- [gyre::check::later_sums]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.later_sums
  (x : Slice (Array Std.U32 16#usize)) (y : Slice (Array Std.U32 16#usize)) :
  Result (Array (Array Std.U32 16#usize) 30#usize)
  := do
  let table ← check.extension
  let out := Array.repeat 30#usize extension.ZERO
  let i := Slice.len x
  let i1 ← core.num.Usize.div_ceil i 16#usize
  check.later_sums_loop0 { start := 0#usize, «end» := i1 } x y table out

/-- [gyre::check::fold_wide]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.fold_wide_loop0_loop0.body
  (v : Slice (Array Std.U32 16#usize)) (at_r : Slice (Array Std.U32 16#usize))
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← 16#usize * s
    let i1 ← i + j
    let i2 := Slice.len v
    if i1 < i2
    then
      let a ← Slice.index_usize at_r j
      let i3 ← 16#usize * s
      let i4 ← i3 + j
      let a1 ← Slice.index_usize v i4
      let a2 ← extension.times a a1
      let sum1 ← extension.plus sum a2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [gyre::check::fold_wide]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.fold_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 16#usize))
  (at_r : Slice (Array Std.U32 16#usize)) (s : Std.Usize)
  (sum : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, sum1) => check.fold_wide_loop0_loop0.body v at_r s iter1 sum1)
    (iter, sum)

/-- [gyre::check::fold_wide]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.fold_wide_loop0.body
  (v : Slice (Array Std.U32 16#usize)) (at_r : Slice (Array Std.U32 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 16#usize))) (alloc.vec.Vec (Array Std.U32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let sum ←
      check.fold_wide_loop0_loop0 { start := 0#usize, «end» := 16#usize } v
        at_r s extension.ZERO
    let out1 ← alloc.vec.Vec.push out sum
    ok (cont (iter1, out1))

/-- [gyre::check::fold_wide]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.fold_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 16#usize))
  (at_r : Slice (Array Std.U32 16#usize))
  (out : alloc.vec.Vec (Array Std.U32 16#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 16#usize))
  := do
  loop
    (fun (iter1, out1) => check.fold_wide_loop0.body v at_r iter1 out1)
    (iter, out)

/-- [gyre::check::fold_wide]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.fold_wide
  (v : Slice (Array Std.U32 16#usize)) (at_r : Slice (Array Std.U32 16#usize))
  :
  Result (alloc.vec.Vec (Array Std.U32 16#usize))
  := do
  let i := Slice.len v
  let i1 ← core.num.Usize.div_ceil i 16#usize
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 16#usize) i1
  let i2 := Slice.len v
  let i3 ← core.num.Usize.div_ceil i2 16#usize
  check.fold_wide_loop0 { start := 0#usize, «end» := i3 } v at_r out

/-- [gyre::check::{gyre::check::Check}::new]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.Check.new_loop0.body
  (gamma : Array Std.U32 16#usize) (iter : core.ops.range.Range Std.Usize)
  (inner : Array (Array Std.U32 16#usize) 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    16#usize) 16#usize)) (Array (Array Std.U32 16#usize) 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inner)
  | some j =>
    let i ← j - 1#usize
    let a ← Array.index_usize inner i
    let a1 ← extension.times a gamma
    let a2 ← Array.update inner j a1
    ok (cont (iter1, a2))

/-- [gyre::check::{gyre::check::Check}::new]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.Check.new_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : Array Std.U32 16#usize)
  (inner : Array (Array Std.U32 16#usize) 16#usize) :
  Result (Array (Array Std.U32 16#usize) 16#usize)
  := do
  loop
    (fun (iter1, inner1) => check.Check.new_loop0.body gamma iter1 inner1)
    (iter, inner)

/-- [gyre::check::{gyre::check::Check}::new]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.Check.new_loop1.body
  (inner : Array (Array Std.U32 16#usize) 16#usize)
  (step : Array Std.U32 16#usize) (iter : core.ops.range.Range Std.Usize)
  (s : field.Shares) (outer : alloc.vec.Vec (Array Std.U32 16#usize))
  (weight : Array Std.U32 16#usize) (z : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    (alloc.vec.Vec (Array Std.U32 16#usize)) × (Array Std.U32 16#usize) ×
    (Array Std.U32 16#usize)) (field.Shares × (alloc.vec.Vec (Array Std.U32
    16#usize)) × (Array Std.U32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, outer, z))
  | some s1 =>
    let outer1 ← alloc.vec.Vec.push outer weight
    let s2 ← lift (Array.to_slice inner)
    let s3 := alloc.vec.Vec.deref s
    let i ← 16#usize * s1
    let a ← check.weigh s2 s3 i
    let a1 ← extension.times weight a
    let z1 ← extension.plus z a1
    let weight1 ← extension.times weight step
    ok (cont (iter1, s, outer1, weight1, z1))

/-- [gyre::check::{gyre::check::Check}::new]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.Check.new_loop1
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (inner : Array (Array Std.U32 16#usize) 16#usize)
  (step : Array Std.U32 16#usize)
  (outer : alloc.vec.Vec (Array Std.U32 16#usize))
  (weight : Array Std.U32 16#usize) (z : Array Std.U32 16#usize) :
  Result (field.Shares × (alloc.vec.Vec (Array Std.U32 16#usize)) × (Array
    Std.U32 16#usize))
  := do
  loop
    (fun (iter1, s1, outer1, weight1, z1) => check.Check.new_loop1.body inner
      step iter1 s1 outer1 weight1 z1)
    (iter, s, outer, weight, z)

/-- [gyre::check::{gyre::check::Check}::new]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Check.new
  (claims : check.Claims) (gamma : Array Std.U32 16#usize) :
  Result check.Check
  := do
  let s ← check.fill claims.x
  let s1 ← check.fill claims.y
  let s2 ← check.fill claims.z
  let a ← extension.constant 1#u32
  let inner := Array.repeat 16#usize a
  let inner1 ←
    check.Check.new_loop0 { start := 1#usize, «end» := 16#usize } gamma inner
  let a1 ← Array.index_usize inner1 15#usize
  let step ← extension.times a1 gamma
  let i := alloc.vec.Vec.len s
  let i1 ← i / 16#usize
  let outer := alloc.vec.Vec.with_capacity (Array Std.U32 16#usize) i1
  let weight ← extension.constant 1#u32
  let i2 := alloc.vec.Vec.len s
  let i3 ← i2 / 16#usize
  let (s3, outer1, z) ←
    check.Check.new_loop1 { start := 0#usize, «end» := i3 } s2 inner1 step
      outer weight extension.ZERO
  ok
    {
      claims := (some { x := s, y := s1, z := s3 }),
      inner := inner1,
      x := outer1,
      y := (alloc.vec.Vec.new (Array Std.U32 16#usize)),
      z
    }

/-- [gyre::check::{gyre::check::Check}::is_short]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Check.is_short (self : check.Check) : Result Bool := do
  let b := core.option.Option.is_none self.claims
  if b
  then let i := alloc.vec.Vec.len self.x
       ok (i = 1#usize)
  else ok false

/-- [gyre::check::{gyre::check::Check}::ask]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.Check.ask_loop.body
  (masks : Slice Std.U32) («at» : Std.Usize)
  (sums : Array (Array Std.U32 16#usize) 30#usize)
  (iter : core.ops.range.Range Std.Usize) (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 16#usize
    let i2 ← i % 16#usize
    let a ← Array.index_usize sums i1
    let i3 ← Array.index_usize a i2
    let i4 ← «at» + i
    let i5 ← Slice.index_usize masks i4
    let i6 ← mldsa.ring.sub i3 i5
    let v ← alloc.vec.Vec.push out i6
    ok (cont (iter1, v))

/-- [gyre::check::{gyre::check::Check}::ask]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.Check.ask_loop
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.U32)
  («at» : Std.Usize) (sums : Array (Array Std.U32 16#usize) 30#usize)
  (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => check.Check.ask_loop.body masks «at» sums iter1 out1)
    (iter, out)

/-- [gyre::check::{gyre::check::Check}::ask]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Check.ask
  (self : check.Check) (masks : Slice Std.U32) («at» : Std.Usize) :
  Result field.Shares
  := do
  let sums ←
    match self.claims with
    | none =>
      let s := alloc.vec.Vec.deref self.x
      let s1 := alloc.vec.Vec.deref self.y
      check.later_sums s s1
    | some claims =>
      let s := alloc.vec.Vec.deref self.x
      check.first_sums claims s
  let out ← field.Shares.with_room check.FOLD_VALUES
  check.Check.ask_loop { start := 0#usize, «end» := check.FOLD_VALUES } masks
    «at» sums out

/-- [gyre::check::{gyre::check::Check}::fold]: loop body 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.Check.fold_loop0.body
  (a : Array (Array Std.U32 16#usize) 16#usize) (opened : Slice Std.U32)
  (masks : Slice Std.U32) («at» : Std.Usize)
  (at_r : alloc.vec.Vec (Array Std.U32 16#usize))
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.U32 16#usize)
  (z : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize) × (Array Std.U32 16#usize)) ((Array Std.U32 16#usize) × (Array
    Std.U32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, z))
  | some u =>
    let i ← u - 1#usize
    let i1 ← 16#usize * i
    let a1 ← extension.read opened i1
    let i2 ← u - 1#usize
    let i3 ← 16#usize * i2
    let i4 ← «at» + i3
    let a2 ← extension.read masks i4
    let h ← extension.plus a1 a2
    let first1 ←
      if u < 16#usize
      then
        do
        let a3 ← Array.index_usize a u
        let a4 ← extension.times a3 h
        extension.minus first a4
      else ok first
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) at_r u
    let a4 ← extension.times a3 h
    let z1 ← extension.plus z a4
    ok (cont (iter1, first1, z1))

/-- [gyre::check::{gyre::check::Check}::fold]: loop 0:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.Check.fold_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 16#usize) 16#usize) (opened : Slice Std.U32)
  (masks : Slice Std.U32) («at» : Std.Usize)
  (at_r : alloc.vec.Vec (Array Std.U32 16#usize))
  (first : Array Std.U32 16#usize) (z : Array Std.U32 16#usize) :
  Result ((Array Std.U32 16#usize) × (Array Std.U32 16#usize))
  := do
  loop
    (fun (iter1, first1, z1) => check.Check.fold_loop0.body a opened masks «at»
      at_r iter1 first1 z1)
    (iter, first, z)

/-- [gyre::check::{gyre::check::Check}::fold]: loop body 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre.check.Check.fold_loop1.body
  (claims : check.Claims) (short : alloc.vec.Vec (Array Std.U32 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 16#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 16#usize)) × (alloc.vec.Vec (Array Std.U32 16#usize)))
    ((alloc.vec.Vec (Array Std.U32 16#usize)) × (alloc.vec.Vec (Array Std.U32
    16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some s =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) v s
    let s1 := alloc.vec.Vec.deref short
    let v2 := claims.x
    let s2 := alloc.vec.Vec.deref v2
    let i ← 16#usize * s
    let a1 ← check.weigh s1 s2 i
    let a2 ← extension.times a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 16#usize)) v s
    let s3 := alloc.vec.Vec.deref short
    let v3 := claims.y
    let s4 := alloc.vec.Vec.deref v3
    let i1 ← 16#usize * s
    let a3 ← check.weigh s3 s4 i1
    let v4 ← alloc.vec.Vec.push v1 a3
    let v5 := index_mut_back a2
    ok (cont (iter1, v5, v4))

/-- [gyre::check::{gyre::check::Check}::fold]: loop 1:
    Source: 'gyre/src/check.rs' -/
@[rust_loop]
def _root_.gyre.check.Check.fold_loop1
  (iter : core.ops.range.Range Std.Usize) (claims : check.Claims)
  (v : alloc.vec.Vec (Array Std.U32 16#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 16#usize))
  (short : alloc.vec.Vec (Array Std.U32 16#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 16#usize)) × (alloc.vec.Vec (Array
    Std.U32 16#usize)))
  := do
  loop
    (fun (iter1, v2, v3) => check.Check.fold_loop1.body claims short iter1 v2
      v3)
    (iter, v, v1)

/-- [gyre::check::{gyre::check::Check}::fold]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Check.fold
  (self : check.Check) (opened : Slice Std.U32) (masks : Slice Std.U32)
  («at» : Std.Usize) (r : Array Std.U32 16#usize) :
  Result check.Check
  := do
  let at_r ← check.weights_at r 31#usize
  let (first, z) ←
    check.Check.fold_loop0 { start := 1#usize, «end» := 31#usize } self.inner
      opened masks «at» at_r self.z extension.ZERO
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
      16#usize)) at_r 0#usize
  let a1 ← extension.times a first
  let a2 ← extension.plus z a1
  let short ← check.weights_at r 16#usize
  match self.claims with
  | none =>
    let s := alloc.vec.Vec.deref self.x
    let s1 := alloc.vec.Vec.deref short
    let x ← check.fold_wide s s1
    let s2 := alloc.vec.Vec.deref self.y
    let s3 := alloc.vec.Vec.deref short
    let y ← check.fold_wide s2 s3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
        self.x
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
        self.y
    let a3 ← extension.constant 1#u32
    let a4 := Array.repeat 16#usize a3
    ok { claims := none, inner := a4, x, y, z := a2 }
  | some claims =>
    let i := alloc.vec.Vec.len self.x
    let v := alloc.vec.Vec.with_capacity (Array Std.U32 16#usize) i
    let i1 := alloc.vec.Vec.len self.x
    let (v1, v2) ←
      check.Check.fold_loop1 { start := 0#usize, «end» := i1 } claims 
        self.x v short
    let a3 ← extension.constant 1#u32
    let a4 := Array.repeat 16#usize a3
    ok { claims := none, inner := a4, x := v1, y := v2, z := a2 }

/-- [gyre::check::{gyre::check::Check}::ask_last]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Check.ask_last
  (self : check.Check) (fresh : Slice Std.U32) : Result field.Shares := do
  let i ← check.LAST_AT
  let i1 ← i + 32#usize
  let a ← extension.read fresh i1
  let i2 ← check.LAST_AT
  let i3 ← i2 + 48#usize
  let b ← extension.read fresh i3
  let a1 ← extension.scaled 2#u32 a
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
      16#usize)) self.x 0#usize
  let a3 ← extension.minus a1 a2
  let a4 ← extension.scaled 2#u32 b
  let a5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
      16#usize)) self.y 0#usize
  let a6 ← extension.minus a4 a5
  let far ← extension.times a3 a6
  let out ← field.Shares.with_room check.LAST_VALUES
  let a7 ← extension.times a b
  let i4 ← check.LAST_AT
  let a8 ← extension.read fresh i4
  let a9 ← extension.minus a7 a8
  let s ← lift (Array.to_slice a9)
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
  let i5 ← check.LAST_AT
  let i6 ← i5 + 16#usize
  let a10 ← extension.read fresh i6
  let a11 ← extension.minus far a10
  let s1 ← lift (Array.to_slice a11)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s1
  ok v1

/-- [gyre::check::{gyre::check::Check}::ends]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.Check.ends
  (self : check.Check) (opened : Slice Std.U32) (fresh : Slice Std.U32)
  (r : Array Std.U32 16#usize) :
  Result (Option field.Shares)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 r
      extension.ZERO
  if b
  then ok none
  else
    let i ← check.LAST_AT
    let i1 ← i + 32#usize
    let a ← extension.read fresh i1
    let i2 ← check.LAST_AT
    let i3 ← i2 + 48#usize
    let b1 ← extension.read fresh i3
    let w ← check.weights_at r 3#usize
    let a1 ← extension.read opened 0#usize
    let i4 ← check.LAST_AT
    let a2 ← extension.read fresh i4
    let near ← extension.plus a1 a2
    let a3 ← extension.read opened 16#usize
    let i5 ← check.LAST_AT
    let i6 ← i5 + 16#usize
    let a4 ← extension.read fresh i6
    let far ← extension.plus a3 a4
    let a5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) w 0#usize
    let a6 ← extension.times a5 self.z
    let a7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) w 1#usize
    let a8 ← extension.times a7 near
    let a9 ← extension.plus a6 a8
    let a10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) w 2#usize
    let a11 ← extension.times a10 far
    let s ← extension.plus a9 a11
    let out ← field.Shares.with_room check.END_VALUES
    let a12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) self.x 0#usize
    let a13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) self.x 0#usize
    let a14 ← extension.minus a a13
    let a15 ← extension.times r a14
    let a16 ← extension.plus a12 a15
    let s1 ← lift (Array.to_slice a16)
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s1
    let a17 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) self.y 0#usize
    let a18 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        16#usize)) self.y 0#usize
    let a19 ← extension.minus b1 a18
    let a20 ← extension.times r a19
    let a21 ← extension.plus a17 a20
    let s2 ← lift (Array.to_slice a21)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s2
    let s3 ← lift (Array.to_slice s)
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v1 s3
    ok (some v2)

/-- [gyre::check::ends_meet]:
    Source: 'gyre/src/check.rs' -/
def _root_.gyre.check.ends_meet (opened : Slice Std.U32) : Result Bool := do
  let a ← extension.read opened 0#usize
  let a1 ← extension.read opened 16#usize
  let a2 ← extension.times a a1
  let a3 ← extension.read opened 32#usize
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a2 a3

end gyre
