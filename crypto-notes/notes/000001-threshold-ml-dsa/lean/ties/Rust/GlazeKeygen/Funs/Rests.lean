-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.GlazeKeygen.Funs.AllocSrcVecMod
import Rust.GlazeKeygen.Funs.Class
import Rust.GlazeKeygen.Funs.Draws
import Rust.GlazeKeygen.Funs.Lib
import Rust.GlazeKeygen.Funs.Points
import Rust.GlazeKeygen.Funs.Sets
import Rust.GlazeKeygen.Funs.ZeroizeSrcLib
import Rust.PingoKeys.Models
import Rust.Std.Extra.SignedNeg
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::rests::BATCH]
    Source: 'glaze/keygen/src/rests.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.rests.BATCH : Std.Usize := 16#usize

/-- [glaze_keygen::rests::SIDE]
    Source: 'glaze/keygen/src/rests.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.rests.SIDE : Std.Usize := 16#usize

/-- [glaze_keygen::rests::noted]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.noted
  {R : Type} (value : core.result.Result R pingo.Abort) (all : alloc.vec.Vec R)
  (refused : Option pingo.Abort) :
  Result ((Option pingo.Abort) × (alloc.vec.Vec R))
  := do
  match value with
  | core.result.Result.Ok value1 =>
    let all1 ← alloc.vec.Vec.push all value1
    ok (refused, all1)
  | core.result.Result.Err now =>
    let a ← lift (core.option.Option.unwrap_or refused now)
    ok (some a, all)

/-- [glaze_keygen::rests::numbers]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.numbers_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w => let out1 ← alloc.vec.Vec.push out w
              ok (cont (iter1, out1))

/-- [glaze_keygen::rests::numbers]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => rests.numbers_loop.body iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::numbers]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.numbers (parts : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize parts
  rests.numbers_loop { start := 0#usize, «end» := parts } out

/-- [glaze_keygen::rests::pass_count]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.pass_count
  (class1 : class.Class) (named1 : Std.Usize) : Result Std.Usize := do
  let i ← class.Class.n class1
  let i1 ← i - 1#usize
  let i2 ← class.Class.m class1
  let i3 ← i2 - 1#usize
  let i4 ← sets.choose i1 i3
  let most ← core.num.Usize.div_ceil i4 8#usize
  let most1 ← if named1 > most
              then ok most
              else ok named1
  part_count most1

/-- [glaze_keygen::rests::part]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.part
  (count : Std.Usize) (w : Std.Usize) (parts : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← count * w
  let i1 ← i / parts
  let i2 ← w + 1#usize
  let i3 ← count * i2
  let i4 ← i3 / parts
  ok (i1, i4)

/-- [glaze_keygen::rests::rounded]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.rounded (y : Std.U64) : Result Std.I64 := do
  let i ← class.WEIGHT - 1#u32
  let i1 ← 1#u64 <<< i
  let i2 ← lift (core.num.U64.wrapping_sub i1 y)
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← i3 >>> class.WEIGHT
  core.num.I64.wrapping_neg i4

/-- [glaze_keygen::rests::settle]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.settle_loop0_loop0.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let a ← Slice.index_usize x j
    let i ← Array.index_usize a c
    let i1 ← mldsa.ring.reduce_signed i
    let (a1, index_mut_back) ← Slice.index_mut_usize x j
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a2 ← Array.update a1 c i2
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::settle]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.settle_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (j : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => rests.settle_loop0_loop0.body j iter1 x1)
    (iter, x)

/-- [glaze_keygen::rests::settle]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.settle_loop0.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let x1 ←
      rests.settle_loop0_loop0 { start := 0#usize, «end» := 256#usize } x j
    ok (cont (iter1, x1))

/-- [glaze_keygen::rests::settle]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.settle_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => rests.settle_loop0.body iter1 x1)
    (iter, x)

/-- [glaze_keygen::rests::settle]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.settle
  (x : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len x
  rests.settle_loop0 { start := 0#usize, «end» := i } x

/-- [glaze_keygen::rests::add_times]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.add_times_loop0_loop0.body
  («by» : Std.I64) («from» : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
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
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (core.num.I64.wrapping_mul i2 «by»)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» j
    let a3 ← Array.update a2 c i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::add_times]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.add_times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  («from» : Slice (Array Std.I32 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.add_times_loop0_loop0.body «by» «from» j iter1
      to1)
    (iter, «to»)

/-- [glaze_keygen::rests::add_times]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.add_times_loop0.body
  («by» : Std.I64) («from» : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let to1 ←
      rests.add_times_loop0_loop0 { start := 0#usize, «end» := 256#usize } «to»
        «by» «from» j
    ok (cont (iter1, to1))

/-- [glaze_keygen::rests::add_times]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.add_times_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  («from» : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.add_times_loop0.body «by» «from» iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::add_times]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.add_times
  («to» : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  («from» : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len «to»
  rests.add_times_loop0 { start := 0#usize, «end» := i } «to» «by» «from»

/-- [glaze_keygen::rests::carry]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.carry_loop.body
  (source : draws.Source) (c : class.Class) (factors : Slice Std.U32)
  (others : Slice Std.U32) (drawn1 : Slice (Array Std.I32 256#usize))
  (polys : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some x =>
    let i ← Slice.index_usize others x
    let holders ← sets.with source.i i
    let i1 ← class.Class.n c
    let i2 ← sets.dealer i1 holders
    let weight ← points.weight factors holders
    let i3 ← polys * x
    let i4 ← x + 1#usize
    let i5 ← polys * i4
    let piece ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) drawn1 { start := i3, «end» := i5 }
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.I64
        256#usize)) «to» { «end» := polys }
    let i6 ← lift (IScalar.cast_fromBool .I64 (i2 = source.i))
    let s1 ← rests.add_times s i6 piece
    let to1 := index_mut_back s1
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
        256#usize)) to1 { start := polys }
    let i7 ← lift (UScalar.hcast .I64 weight)
    let s3 ← rests.add_times s2 i7 piece
    let to2 := index_mut_back1 s3
    ok (cont (iter1, to2))

/-- [glaze_keygen::rests::carry]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.carry_loop
  (source : draws.Source) (iter : core.ops.range.Range Std.Usize)
  (c : class.Class) (factors : Slice Std.U32) (others : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I64 256#usize)) (polys : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.carry_loop.body source c factors others drawn1
      polys iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::carry]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.carry
  (source : draws.Source) (factors : Slice Std.U32) (others : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let polys ← class.Class.polys source.class
  let i := Slice.len others
  let to1 ←
    rests.carry_loop source { start := 0#usize, «end» := i } source.class
      factors others drawn1 «to» polys
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) to1 { start := polys }
  let s1 ← rests.settle s
  ok (index_mut_back s1)

/-- [glaze_keygen::rests::add_short]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.add_short_loop0_loop0.body
  («from» : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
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
    let i2 ← lift (core.num.I32.wrapping_add i i1)
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» j
    let a3 ← Array.update a2 c i2
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::add_short]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.add_short_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I32 256#usize))
  («from» : Slice (Array Std.I32 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.add_short_loop0_loop0.body «from» j iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::add_short]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.add_short_loop0.body
  («from» : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let to1 ←
      rests.add_short_loop0_loop0 { start := 0#usize, «end» := 256#usize } «to»
        «from» j
    ok (cont (iter1, to1))

/-- [glaze_keygen::rests::add_short]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.add_short_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I32 256#usize))
  («from» : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.add_short_loop0.body «from» iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::add_short]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.add_short
  («to» : Slice (Array Std.I32 256#usize))
  («from» : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len «to»
  rests.add_short_loop0 { start := 0#usize, «end» := i } «to» «from»

/-- [glaze_keygen::rests::tally]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.tally_loop0_loop0.body
  (polys : Std.Usize) (drawn1 : Slice (Array Std.I32 256#usize))
  (x : Std.Usize) («to» : Slice (Array Std.I32 256#usize)) (left : Std.U32) :
  Result (ControlFlow ((Slice (Array Std.I32 256#usize)) × Std.U32) (Slice
    (Array Std.I32 256#usize)))
  := do
  if left != 0#u32
  then
    let i ← core.num.U32.trailing_zeros left
    let i1 ← lift (UScalar.cast .Usize i)
    let «at» ← i1 * polys
    let i2 ← «at» + polys
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I32 256#usize))
        «to» { start := «at», «end» := i2 }
    let i3 ← polys * x
    let i4 ← x + 1#usize
    let i5 ← polys * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) drawn1 { start := i3, «end» := i5 }
    let s2 ← rests.add_short s s1
    let i6 ← left - 1#u32
    let left1 ← lift (left &&& i6)
    let to1 := index_mut_back s2
    ok (cont (to1, left1))
  else ok (done «to»)

/-- [glaze_keygen::rests::tally]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.tally_loop0_loop0
  (polys : Std.Usize) (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I32 256#usize)) (x : Std.Usize) (left : Std.U32) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (to1, left1) => rests.tally_loop0_loop0.body polys drawn1 x to1 left1)
    («to», left)

/-- [glaze_keygen::rests::tally]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.tally_loop0.body
  (polys : Std.Usize) (batch : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize)) (alone : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some x =>
    let i ← Slice.index_usize batch x
    let left ← if i = 0#u32
               then ok alone
               else Slice.index_usize batch x
    let to1 ← rests.tally_loop0_loop0 polys drawn1 «to» x left
    ok (cont (iter1, to1))

/-- [glaze_keygen::rests::tally]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.tally_loop0
  (iter : core.ops.range.Range Std.Usize) (polys : Std.Usize)
  (batch : Slice Std.U32) (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I32 256#usize)) (alone : Std.U32) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.tally_loop0.body polys batch drawn1 alone iter1
      to1)
    (iter, «to»)

/-- [glaze_keygen::rests::tally]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.tally
  (polys : Std.Usize) (batch : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len «to»
  let i1 ← i / polys
  let i2 ← i1 - 1#usize
  let alone ← 1#u32 <<< i2
  let i3 := Slice.len batch
  rests.tally_loop0 { start := 0#usize, «end» := i3 } polys batch drawn1 «to»
    alone

/-- [glaze_keygen::rests::add_long]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.add_long_loop0_loop0.body
  («from» : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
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
    let i2 ← lift (core.num.I64.wrapping_add i i1)
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» j
    let a3 ← Array.update a2 c i2
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::add_long]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.add_long_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize))
  («from» : Slice (Array Std.I64 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.add_long_loop0_loop0.body «from» j iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::add_long]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.add_long_loop0.body
  («from» : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let to1 ←
      rests.add_long_loop0_loop0 { start := 0#usize, «end» := 256#usize } «to»
        «from» j
    ok (cont (iter1, to1))

/-- [glaze_keygen::rests::add_long]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.add_long_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize))
  («from» : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, to1) => rests.add_long_loop0.body «from» iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::add_long]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.add_long
  («to» : Slice (Array Std.I64 256#usize))
  («from» : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len «to»
  rests.add_long_loop0 { start := 0#usize, «end» := i } «to» «from»

/-- [glaze_keygen::rests::{glaze_keygen::rests::Totals}::new]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Totals.new
  (class1 : class.Class) :
  Result (core.result.Result rests.Totals pingo.Abort)
  := do
  let i ← class.Class.polys class1
  let i1 ← 2#usize * i
  let a := Array.repeat 256#usize 0#i64
  let r ←
    room (core.clone.CloneArray 256#usize core.clone.CloneI64)
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) i1 a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← class.Class.n class1
    let i3 ← class.Class.polys class1
    let i4 ← i2 * i3
    let a1 := Array.repeat 256#usize 0#i32
    let r1 ←
      room (core.clone.CloneArray 256#usize core.clone.CloneI32)
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) i4 a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok { carried := val, common := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rests.Totals (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rests.Totals (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::{glaze_keygen::rests::Totals}::add]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Totals.add
  (self : rests.Totals) (other : rests.Totals) : Result rests.Totals := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) self.carried
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
      other.carried
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← rests.add_long s s1
  let (v2, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) self.common
  let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) other.common
  let s4 := alloc.vec.Vec.deref v3
  let s5 ← rests.add_short s3 s4
  let v4 := deref_mut_back1 s2
  let z := deref_mut_back v4
  let v5 := deref_mut_back3 s5
  let z1 := deref_mut_back2 v5
  ok { carried := z, common := z1 }

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::new]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Plan.new_loop.body
  (c : class.Class) (iter : core.ops.range.Range Std.Usize)
  (levels : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done levels)
  | some a =>
    let i ← class.Class.n c
    let i1 ← i - 1#usize
    let v ← sets.subsets i1 a
    let levels1 ← alloc.vec.Vec.push levels v
    ok (cont (iter1, levels1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::new]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Plan.new_loop
  (iter : core.ops.range.Range Std.Usize) (c : class.Class)
  (levels : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, levels1) => rests.Plan.new_loop.body c iter1 levels1)
    (iter, levels)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::new]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Plan.new
  (source : draws.Source) (parts : Std.Usize) : Result rests.Plan := do
  let i ← class.Class.m source.class
  let levels := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let i1 ← class.Class.m source.class
  let levels1 ←
    rests.Plan.new_loop { start := 0#usize, «end» := i1 } source.class levels
  let i2 ← class.Class.n source.class
  let v ← points.factors i2 source.i
  ok { levels := levels1, factors := v, parts }

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::sets]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Plan.sets
  (self : rests.Plan) (a : Std.Usize) (w : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) self.levels a
  let i := alloc.vec.Vec.len v
  let («from», «to») ← rests.part i w self.parts
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) self.levels a
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v1
    { start := «from», «end» := «to» }

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::count]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Plan.count_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some a =>
    let s ← rests.Plan.sets { levels := v, factors := v1, parts := i } a w
    let i1 := Slice.len s
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::count]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Plan.count_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (w : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => rests.Plan.count_loop.body v v1 i w iter1 count1)
    (iter, count)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::count]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Plan.count
  (self : rests.Plan) (w : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.levels
  rests.Plan.count_loop { start := 0#usize, «end» := i } self.levels
    self.factors self.parts w 0#usize

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::starts]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Plan.starts_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, next))
  | some w =>
    let out1 ← alloc.vec.Vec.push out next
    let i1 ← rests.Plan.count { levels := v, factors := v1, parts := i } w
    let next1 ← next + i1
    ok (cont (iter1, out1, next1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::starts]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Plan.starts_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (out : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, next1) => rests.Plan.starts_loop.body v v1 i iter1 out1
      next1)
    (iter, out, next)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Plan}::starts]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Plan.starts
  (self : rests.Plan) : Result ((alloc.vec.Vec Std.Usize) × Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize self.parts
  rests.Plan.starts_loop { start := 0#usize, «end» := self.parts } self.levels
    self.factors self.parts out 0#usize

/-- [glaze_keygen::rests::{glaze_keygen::rests::Worker}::new]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Worker.new
  (source : draws.Source) :
  Result (core.result.Result rests.Worker pingo.Abort)
  := do
  let i ← class.Class.polys source.class
  let i1 ← rests.BATCH * i
  let a := Array.repeat 256#usize 0#i32
  let r ←
    room (core.clone.CloneArray 256#usize core.clone.CloneI32)
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes)) i1 a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← draws.Source.scratch source
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← rests.Totals.new source.class
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok
          { batch := val, scratch := val1, totals := val2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          rests.Worker (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rests.Worker (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rests.Worker (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::{glaze_keygen::rests::Worker}::make]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Worker.make
  (self : rests.Worker) (source : draws.Source) (seeds : Slice Std.U8)
  (a : Std.Usize) (batch : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × rests.Worker)
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) self.batch
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (b, r, s1) ← draws.Source.draw source seeds a batch self.scratch s
  if b
  then
    let v1 := deref_mut_back1 s1
    let z := deref_mut_back v1
    ok (core.result.Result.Ok (), { self with batch := z, scratch := r })
  else
    let v1 := deref_mut_back1 s1
    let z := deref_mut_back v1
    ok (core.result.Result.Err pingo.Abort.Own,
      { self with batch := z, scratch := r })

/-- [glaze_keygen::rests::{glaze_keygen::rests::Worker}::count]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Worker.count
  (self : rests.Worker) (source : draws.Source) (factors : Slice Std.U32)
  (a : Std.Usize) (batch : Slice Std.U32) :
  Result rests.Worker
  := do
  let i ← a + 1#usize
  let i1 ← class.Class.m source.class
  let self1 ←
    if i = i1
    then
      do
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) self.batch
      let s := alloc.vec.Vec.deref v
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes))) self.totals.carried
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ← rests.carry source factors batch s s1
      let v2 := deref_mut_back1 s2
      let z := deref_mut_back v2
      ok { self with totals := { self.totals with carried := z } }
    else ok self
  let i2 ← class.Class.polys source.class
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) self1.batch
  let s := alloc.vec.Vec.deref v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
      self1.totals.common
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 ← rests.tally i2 batch s s1
  let v2 := deref_mut_back1 s2
  let z := deref_mut_back v2
  ok { self1 with totals := { self1.totals with common := z } }

/-- [glaze_keygen::rests::{glaze_keygen::rests::Worker}::draw]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Worker.draw
  (self : rests.Worker) (source : draws.Source) (seeds : Slice Std.U8)
  (factors : Slice Std.U32) (a : Std.Usize) (batch : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × rests.Worker)
  := do
  let (r, self1) ← rests.Worker.make self source seeds a batch
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let self2 ← rests.Worker.count self1 source factors a batch
    ok (core.result.Result.Ok (), self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r1, self1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Direct}::share]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Direct.share
  (self : rests.Direct) (x : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) self.sums
  let i ← 2#usize * x
  let i1 ← i * self.polys
  let i2 ← 2#usize * x
  let i3 ← i2 + 1#usize
  let i4 ← i3 * self.polys
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
    Std.I64 256#usize)) v { start := i1, «end» := i4 }

/-- [glaze_keygen::rests::{glaze_keygen::rests::Direct}::rest]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Direct.rest
  (self : rests.Direct) (x : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) self.sums
  let i ← 2#usize * x
  let i1 ← i + 1#usize
  let i2 ← i1 * self.polys
  let i3 ← 2#usize * x
  let i4 ← i3 + 2#usize
  let i5 ← i4 * self.polys
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
    Std.I64 256#usize)) v { start := i2, «end» := i5 }

/-- [glaze_keygen::rests::place]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.place_loop.body
  (sizes : Slice Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    Std.Usize pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Err pingo.Abort.Refused))
  | some x =>
    let i ← Slice.index_usize sizes x
    if i = size
    then ok (done (core.result.Result.Ok x))
    else ok (cont iter1)

/-- [glaze_keygen::rests::place]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.place_loop
  (iter : core.ops.range.Range Std.Usize) (sizes : Slice Std.Usize)
  (size : Std.Usize) :
  Result (core.result.Result Std.Usize pingo.Abort)
  := do
  loop
    (fun iter1 => rests.place_loop.body sizes size iter1)
    iter

/-- [glaze_keygen::rests::place]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.place
  (sizes : Slice Std.Usize) (size : Std.Usize) :
  Result (core.result.Result Std.Usize pingo.Abort)
  := do
  let i := Slice.len sizes
  rests.place_loop { start := 0#usize, «end» := i } sizes size

/-- [glaze_keygen::rests::places]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.places_loop.body
  (sizes : Slice Std.Usize) (asked : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (core.result.Result (alloc.vec.Vec Std.Usize) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some x =>
    let i ← Slice.index_usize asked x
    let i1 ← sets.size i
    let r ← rests.place sizes i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.Usize) (core.convert.FromSame pingo.Abort)
          residual
      ok (done r1)

/-- [glaze_keygen::rests::places]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.places_loop
  (iter : core.ops.range.Range Std.Usize) (sizes : Slice Std.Usize)
  (asked : Slice Std.U32) (out : alloc.vec.Vec Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) pingo.Abort)
  := do
  loop
    (fun (iter1, out1) => rests.places_loop.body sizes asked iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::places]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.places
  (sizes : Slice Std.Usize) (asked : Slice Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) pingo.Abort)
  := do
  let i := Slice.len asked
  let r ← space Std.Usize i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len asked
    rests.places_loop { start := 0#usize, «end» := i1 } sizes asked val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::{glaze_keygen::rests::Asked}::new]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Asked.new_loop0.body
  (i : Std.Usize) (asked : Slice Std.U32) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (idle : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done idle)
  | some x =>
    let i1 ← Slice.index_usize asked x
    let i2 ← lift (~~~ i1)
    let i3 ← sets.without i i2
    let i4 ← 1#u32 <<< n
    let i5 ← i4 - 1#u32
    let i6 ← lift (i3 &&& i5)
    let idle1 ← alloc.vec.Vec.push idle i6
    ok (cont (iter1, idle1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Asked}::new]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Asked.new_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (asked : Slice Std.U32) (n : Std.Usize) (idle : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, idle1) => rests.Asked.new_loop0.body i asked n iter1 idle1)
    (iter, idle)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Asked}::new]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Asked.new_loop1.body
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (iter : core.ops.range.Range Std.Usize)
  (tables1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.I64)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.I64))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done tables1)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        x
    let v3 ←
      class.Class.table
        { list := l, rows := v, sizes := v1, levels := v2, centre := o } i
    let tables2 ← alloc.vec.Vec.push tables1 v3
    ok (cont (iter1, tables2))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Asked}::new]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Asked.new_loop1
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (v : alloc.vec.Vec glaze.params.Row) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize))
  (tables1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  := do
  loop
    (fun (iter1, tables2) => rests.Asked.new_loop1.body l v v1 v2 o iter1
      tables2)
    (iter, tables1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Asked}::new]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Asked.new
  (source : draws.Source) (asked : Slice Std.U32) :
  Result (core.result.Result rests.Asked pingo.Abort)
  := do
  let i ← class.Class.n source.class
  let n ← i - 1#usize
  let i1 := Slice.len asked
  let r ← space Std.U32 i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref source.class.sizes
    let r1 ← rests.places s asked
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i2 := Slice.len asked
      let idle ←
        rests.Asked.new_loop0 { start := 0#usize, «end» := i2 } source.i asked
          n val
      let i3 := alloc.vec.Vec.len source.class.sizes
      let tables1 :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec (alloc.vec.Vec Std.I64)) i3
      let i4 := alloc.vec.Vec.len source.class.sizes
      let tables2 ←
        rests.Asked.new_loop1 { start := 0#usize, «end» := i4 }
          source.class.list source.class.rows source.class.sizes
          source.class.levels source.class.centre tables1
      ok (core.result.Result.Ok { idle, sized := val1, tables := tables2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rests.Asked (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rests.Asked (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::round]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.round_loop0_loop0.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let a ← Slice.index_usize x j
    let i ← Array.index_usize a c
    let i1 ← lift (IScalar.hcast .U64 i)
    let i2 ← rests.rounded i1
    let (a1, index_mut_back) ← Slice.index_mut_usize x j
    let a2 ← Array.update a1 c i2
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::round]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.round_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (j : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => rests.round_loop0_loop0.body j iter1 x1)
    (iter, x)

/-- [glaze_keygen::rests::round]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.round_loop0.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let x1 ←
      rests.round_loop0_loop0 { start := 0#usize, «end» := 256#usize } x j
    ok (cont (iter1, x1))

/-- [glaze_keygen::rests::round]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.round_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => rests.round_loop0.body iter1 x1)
    (iter, x)

/-- [glaze_keygen::rests::round]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.round
  (x : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len x
  rests.round_loop0 { start := 0#usize, «end» := i } x

/-- [glaze_keygen::rests::ended]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.ended_loop.body
  (polys : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let i ← 2#usize * x
    let i1 ← i + 1#usize
    let i2 ← i1 * polys
    let i3 ← 2#usize * x
    let i4 ← i3 + 2#usize
    let i5 ← i4 * polys
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 256#usize)) v { start := i2, «end» := i5 }
    let s1 ← rests.round s
    let v1 := index_mut_back s1
    let sums1 := deref_mut_back v1
    ok (cont (iter1, sums1))

/-- [glaze_keygen::rests::ended]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.ended_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (polys : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sums1) => rests.ended_loop.body polys iter1 sums1)
    (iter, sums)

/-- [glaze_keygen::rests::ended]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.ended
  (source : draws.Source) (count : Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (totals : rests.Totals) :
  Result rests.Direct
  := do
  let polys ← class.Class.polys source.class
  let sums1 ← rests.ended_loop { start := 0#usize, «end» := count } sums polys
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
      totals.carried
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      (Array Std.I64 256#usize)) v { start := polys }
  let s1 ← rests.settle s
  let v1 := index_mut_back s1
  let z := deref_mut_back v1
  ok { sums := sums1, polys, totals := { totals with carried := z } }

/-- [glaze_keygen::rests::joined]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.joined_loop.body
  (parts : alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
  256#usize))) × rests.Totals)) (iter : core.ops.range.Range Std.Usize)
  (sum : ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
  rests.Totals)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ((zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))) × rests.Totals))
    ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
    rests.Totals))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => let (z, t) := sum
            ok (done (z, t))
  | some w =>
    let (z, t) := sum
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        z
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (z1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
        rests.Totals)) parts w
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        z1
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← rests.add_long s s1
    let (_, t1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
        rests.Totals)) parts w
    let t2 ← rests.Totals.add t t1
    let v2 := deref_mut_back1 s2
    let z2 := deref_mut_back v2
    ok (cont (iter1, (z2, t2)))

/-- [glaze_keygen::rests::joined]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
  256#usize))) × rests.Totals))
  (sum : ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
  rests.Totals)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
    rests.Totals)
  := do
  loop
    (fun (iter1, sum1) => rests.joined_loop.body parts iter1 sum1)
    (iter, sum)

/-- [glaze_keygen::rests::joined]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.joined
  (parts : alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
  256#usize))) × rests.Totals)) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × rests.Totals) pingo.Abort)
  := do
  let (o, parts1) ← alloc.vec.Vec.pop Global parts
  let r ← core.option.Option.ok_or o pingo.Abort.Refused
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len parts1
    let (z, t) ← rests.joined_loop { start := 0#usize, «end» := i } parts1 val
    ok (core.result.Result.Ok (z, t))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
      rests.Totals) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::fold]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.fold_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let a := Array.repeat 256#usize 0#i32
    let s ← Slice.update sums j a
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::fold]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.fold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sums1) => rests.fold_loop0_loop0.body iter1 sums1)
    (iter, sums)

/-- [glaze_keygen::rests::fold]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.fold_loop0.body
  (class1 : class.Class) (weights : Slice Std.I64) (polys : Std.Usize)
  (last : Bool) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × (Slice (Array Std.I64 256#usize))) ((Slice (Array Std.I32
    256#usize)) × (Slice (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, out))
  | some idle =>
    let split ←
      if last
      then
        do
        let i ← class.Class.scale class1
        let i1 ← class.Class.m class1
        let i2 ← i1 - idle
        let i3 ← lift (UScalar.hcast .I64 i2)
        i / i3
      else ok 0#i64
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.I64
        256#usize)) out { «end» := polys }
    let i ← idle * polys
    let i1 ← idle + 1#usize
    let i2 ← i1 * polys
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) sums { start := i, «end» := i2 }
    let s2 ← rests.add_times s split s1
    let out1 := index_mut_back s2
    let (s3, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
        256#usize)) out1 { start := polys }
    let i3 ← Slice.index_usize weights idle
    let i4 ← idle * polys
    let i5 ← idle + 1#usize
    let i6 ← i5 * polys
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) sums { start := i4, «end» := i6 }
    let s5 ← rests.add_times s3 i3 s4
    let i7 ← idle * polys
    let i8 ← idle + 1#usize
    let i9 ← i8 * polys
    let out2 := index_mut_back1 s5
    let sums1 ← rests.fold_loop0_loop0 { start := i7, «end» := i9 } sums
    ok (cont (iter1, sums1, out2))

/-- [glaze_keygen::rests::fold]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.fold_loop0
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (weights : Slice Std.I64) (sums : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.I64 256#usize)) (polys : Std.Usize) (last : Bool) :
  Result ((Slice (Array Std.I32 256#usize)) × (Slice (Array Std.I64
    256#usize)))
  := do
  loop
    (fun (iter1, sums1, out1) => rests.fold_loop0.body class1 weights polys
      last iter1 sums1 out1)
    (iter, sums, out)

/-- [glaze_keygen::rests::fold]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.fold
  (class1 : class.Class) (a : Std.Usize) (weights : Slice Std.I64)
  (sums : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.I64 256#usize)) :
  Result ((Slice (Array Std.I32 256#usize)) × (Slice (Array Std.I64
    256#usize)))
  := do
  let polys ← class.Class.polys class1
  let i ← a + 1#usize
  let i1 ← class.Class.m class1
  let i2 := Slice.len weights
  rests.fold_loop0 { start := 0#usize, «end» := i2 } class1 weights sums out
    polys (i = i1)

/-- [glaze_keygen::rests::gather]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.gather_loop0_loop0.body
  (class1 : class.Class) (idle : Slice Std.U32) (batch : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize)) (polys : Std.Usize)
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let i ← class.Class.m class1
    let i1 ← s * i
    let i2 ← Slice.index_usize batch x
    let i3 ← Slice.index_usize idle s
    let i4 ← lift (i2 &&& i3)
    let i5 ← sets.size i4
    let i6 ← i1 + i5
    let «at» ← i6 * polys
    let i7 ← «at» + polys
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I32 256#usize))
        sums { start := «at», «end» := i7 }
    let i8 ← polys * x
    let i9 ← x + 1#usize
    let i10 ← polys * i9
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) drawn1 { start := i8, «end» := i10 }
    let s3 ← rests.add_short s1 s2
    let sums1 := index_mut_back s3
    ok (cont (iter1, sums1))

/-- [glaze_keygen::rests::gather]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.gather_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (idle : Slice Std.U32) (batch : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize))
  (sums : Slice (Array Std.I32 256#usize)) (polys : Std.Usize) (s : Std.Usize)
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sums1) => rests.gather_loop0_loop0.body class1 idle batch
      drawn1 polys s iter1 sums1)
    (iter, sums)

/-- [glaze_keygen::rests::gather]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.gather_loop0.body
  (class1 : class.Class) (idle : Slice Std.U32) (batch : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize)) (polys : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let i := Slice.len batch
    let sums1 ←
      rests.gather_loop0_loop0 { start := 0#usize, «end» := i } class1 idle
        batch drawn1 sums polys s
    ok (cont (iter1, sums1))

/-- [glaze_keygen::rests::gather]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.gather_loop0
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (idle : Slice Std.U32) (batch : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize))
  (sums : Slice (Array Std.I32 256#usize)) (polys : Std.Usize) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sums1) => rests.gather_loop0.body class1 idle batch drawn1
      polys iter1 sums1)
    (iter, sums)

/-- [glaze_keygen::rests::gather]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.gather
  (class1 : class.Class) (idle : Slice Std.U32) (batch : Slice Std.U32)
  (drawn1 : Slice (Array Std.I32 256#usize))
  (sums : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let polys ← class.Class.polys class1
  let i := Slice.len idle
  rests.gather_loop0 { start := 0#usize, «end» := i } class1 idle batch drawn1
    sums polys

/-- [glaze_keygen::rests::gathered]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.gathered_loop.body
  (source : draws.Source) (seeds : Slice Std.U8) (plan : rests.Plan)
  (idle : Slice Std.U32) (a : Std.Usize) (sets1 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (worker : rests.Worker)
  (sums : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rests.Worker × (Slice
    (Array Std.I32 256#usize))) ((core.result.Result Unit pingo.Abort) ×
    rests.Worker × (Slice (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), worker, sums))
  | some «at» =>
    let i ← rests.BATCH * «at»
    let i1 := Slice.len sets1
    let i2 ← «at» + 1#usize
    let i3 ← rests.BATCH * i2
    let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i3
    let batch ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) sets1 { start := i, «end» := i4 }
    let (r, worker1) ← rests.Worker.make worker source seeds a batch
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) worker1.batch
      let s := alloc.vec.Vec.deref v
      let sums1 ← rests.gather source.class idle batch s sums
      let s1 := alloc.vec.Vec.deref plan.factors
      let worker2 ← rests.Worker.count worker1 source s1 a batch
      ok (cont (iter1, worker2, sums1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, worker1, sums))

/-- [glaze_keygen::rests::gathered]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.gathered_loop
  (iter : core.ops.range.Range Std.Usize) (source : draws.Source)
  (seeds : Slice Std.U8) (plan : rests.Plan) (idle : Slice Std.U32)
  (a : Std.Usize) (worker : rests.Worker)
  (sums : Slice (Array Std.I32 256#usize)) (sets1 : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × rests.Worker × (Slice (Array
    Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, worker1, sums1) => rests.gathered_loop.body source seeds plan
      idle a sets1 iter1 worker1 sums1)
    (iter, worker, sums)

/-- [glaze_keygen::rests::gathered]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.gathered
  (source : draws.Source) (seeds : Slice Std.U8) (plan : rests.Plan)
  (idle : Slice Std.U32) (a : Std.Usize) (w : Std.Usize)
  (worker : rests.Worker) (sums : Slice (Array Std.I32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × rests.Worker × (Slice (Array
    Std.I32 256#usize)))
  := do
  let sets1 ← rests.Plan.sets plan a w
  let i := Slice.len sets1
  let i1 ← core.num.Usize.div_ceil i rests.BATCH
  rests.gathered_loop { start := 0#usize, «end» := i1 } source seeds plan idle
    a worker sums sets1

/-- [glaze_keygen::rests::direct_part]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.direct_part_loop0_loop0.body
  (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  (class1 : class.Class) (m : Std.Usize) (polys : Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 256#usize)))) ((zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums))
  | some x =>
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let i ← x * m
    let i1 ← i * polys
    let i2 ← x + 1#usize
    let i3 ← i2 * m
    let i4 ← i3 * polys
    let (own, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) v2 { start := i1, «end» := i4 }
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v x
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.I64))) v1 i5
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) v3 a
    let s := alloc.vec.Vec.deref v4
    let (v5, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        out
    let i6 ← 2#usize * x
    let i7 ← i6 * polys
    let i8 ← x + 1#usize
    let i9 ← 2#usize * i8
    let i10 ← i9 * polys
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 256#usize)) v5 { start := i7, «end» := i10 }
    let (own1, s2) ← rests.fold class1 a s own s1
    let v6 := index_mut_back1 s2
    let out1 := deref_mut_back1 v6
    let v7 := index_mut_back own1
    let sums1 := deref_mut_back v7
    ok (cont (iter1, out1, sums1))

/-- [glaze_keygen::rests::direct_part]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.direct_part_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  (class1 : class.Class) (m : Std.Usize) (polys : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (a : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  loop
    (fun (iter1, out1, sums1) => rests.direct_part_loop0_loop0.body v v1 class1
      m polys a iter1 out1 sums1)
    (iter, out, sums)

/-- [glaze_keygen::rests::direct_part]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.direct_part_loop0.body
  (class1 : class.Class) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape)
  (a2 : Array pingo.stream.Label 2#usize) (seeds : Slice Std.U8)
  (plan : rests.Plan) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) (w : Std.Usize)
  (class2 : class.Class) (count : Std.Usize) (m : Std.Usize)
  (polys : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (worker : rests.Worker) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 256#usize))) × rests.Worker)
    (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × rests.Totals) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (out, worker.totals)))
  | some a3 =>
    let s := alloc.vec.Vec.deref v1
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let (r, worker1, s2) ←
      rests.gathered
        { «class» := class1, i, sid := a, salt := a1, shapes := v, labels := a2
        } seeds plan s a3 w worker s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v5 := deref_mut_back1 s2
      let sums1 := deref_mut_back v5
      let (out1, sums2) ←
        rests.direct_part_loop0_loop0 { start := 0#usize, «end» := count } v2
          v3 class2 m polys out sums1 a3
      ok (cont (iter1, out1, sums2, worker1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
          rests.Totals) (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_keygen::rests::direct_part]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.direct_part_loop0
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (a2 : Array pingo.stream.Label 2#usize)
  (seeds : Slice Std.U8) (plan : rests.Plan) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) (w : Std.Usize)
  (class2 : class.Class) (count : Std.Usize) (m : Std.Usize)
  (polys : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (worker : rests.Worker) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × rests.Totals) pingo.Abort)
  := do
  loop
    (fun (iter1, out1, sums1, worker1) => rests.direct_part_loop0.body class1 i
      a a1 v a2 seeds plan v1 v2 v3 w class2 count m polys iter1 out1 sums1
      worker1)
    (iter, out, sums, worker)

/-- [glaze_keygen::rests::direct_part]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.direct_part
  (source : draws.Source) (seeds : Slice Std.U8) (plan : rests.Plan)
  (asked : rests.Asked) (w : Std.Usize) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × rests.Totals) pingo.Abort)
  := do
  let count := alloc.vec.Vec.len asked.idle
  let m ← class.Class.m source.class
  let polys ← class.Class.polys source.class
  let i ← 2#usize * count
  let i1 ← i * polys
  let a := Array.repeat 256#usize 0#i64
  let r ←
    room (core.clone.CloneArray 256#usize core.clone.CloneI64)
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) i1 a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← count * m
    let i3 ← i2 * polys
    let a1 := Array.repeat 256#usize 0#i32
    let r1 ←
      room (core.clone.CloneArray 256#usize core.clone.CloneI32)
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) i3 a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← rests.Worker.new source
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        rests.direct_part_loop0 { start := 0#usize, «end» := m } source.class
          source.i source.sid source.salt source.shapes source.labels seeds
          plan asked.idle asked.sized asked.tables w source.class count m polys
          val val1 val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
          rests.Totals) (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
        rests.Totals) (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
      rests.Totals) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::summed]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.summed_loop.body
  (c : class.Class) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape)
  (a2 : Array pingo.stream.Label 2#usize) (seeds : Slice Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v2 : alloc.vec.Vec Std.U32)
  (i1 : Std.Usize) (sets1 : rests.Asked)
  (iter : core.ops.range.Range Std.Usize) (items : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
  256#usize))) × rests.Totals)) (refused : Option pingo.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I64 256#usize))) × rests.Totals)) × (Option pingo.Abort))
    ((alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × rests.Totals)) × (Option pingo.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, refused))
  | some «at» =>
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        items «at»
    let (w, i3) ← core.mem.take core.default.DefaultUsize i2
    let r ←
      rests.direct_part
        { «class» := c, i, sid := a, salt := a1, shapes := v, labels := a2 }
        seeds { levels := v1, factors := v2, parts := i1 } sets1 w
    let (refused1, all1) ← rests.noted r all refused
    let items1 := index_mut_back i3
    ok (cont (iter1, items1, all1, refused1))

/-- [glaze_keygen::rests::summed]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.summed_loop
  (iter : core.ops.range.Range Std.Usize) (c : class.Class) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (a2 : Array pingo.stream.Label 2#usize)
  (seeds : Slice Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec Std.U32) (i1 : Std.Usize) (sets1 : rests.Asked)
  (items : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
  256#usize))) × rests.Totals)) (refused : Option pingo.Abort) :
  Result ((alloc.vec.Vec ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × rests.Totals)) × (Option pingo.Abort))
  := do
  loop
    (fun (iter1, items1, all1, refused1) => rests.summed_loop.body c i a a1 v
      a2 seeds v1 v2 i1 sets1 iter1 items1 all1 refused1)
    (iter, items, all, refused)

/-- [glaze_keygen::rests::summed]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.summed
  {W : Type} (WorkersInst : Workers W) (source : draws.Source)
  (seeds : Slice Std.U8) (asked : Slice Std.U32) (workers : W) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × rests.Totals) pingo.Abort)
  := do
  let i ← WorkersInst.count workers
  let i1 ← rests.pass_count source.class i
  let plan ← rests.Plan.new source i1
  let r ← rests.Asked.new source asked
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let items ← rests.numbers plan.parts
    let i2 := alloc.vec.Vec.len items
    let (all, refused) ←
      rests.summed_loop { start := 0#usize, «end» := i2 } source.class 
        source.i source.sid source.salt source.shapes source.labels seeds
        plan.levels plan.factors plan.parts val items (alloc.vec.Vec.new
        ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
        rests.Totals)) none
    let r1 ←
      match refused with
      | none => ok (core.result.Result.Ok all)
      | some first => ok (core.result.Result.Err first)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => rests.joined val1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
        rests.Totals) (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
      rests.Totals) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::equal]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.equal_loop0_loop0.body
  (a : Slice (Array Std.I64 256#usize)) (b : Slice (Array Std.I64 256#usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some c =>
    let a1 ← Slice.index_usize a j
    let i ← Array.index_usize a1 c
    let a2 ← Slice.index_usize b j
    let i1 ← Array.index_usize a2 c
    let i2 ← lift (i ^^^ i1)
    let d1 ← lift (d ||| i2)
    ok (cont (iter1, d1))

/-- [glaze_keygen::rests::equal]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.equal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I64 256#usize))
  (b : Slice (Array Std.I64 256#usize)) (d : Std.I64) (j : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, d1) => rests.equal_loop0_loop0.body a b j iter1 d1)
    (iter, d)

/-- [glaze_keygen::rests::equal]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.equal_loop0.body
  (a : Slice (Array Std.I64 256#usize)) (b : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some j =>
    let d1 ←
      rests.equal_loop0_loop0 { start := 0#usize, «end» := 256#usize } a b d j
    ok (cont (iter1, d1))

/-- [glaze_keygen::rests::equal]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.equal_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I64 256#usize))
  (b : Slice (Array Std.I64 256#usize)) (d : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, d1) => rests.equal_loop0.body a b iter1 d1)
    (iter, d)

/-- [glaze_keygen::rests::equal]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.equal
  (a : Slice (Array Std.I64 256#usize)) (b : Slice (Array Std.I64 256#usize)) :
  Result Bool
  := do
  let i := Slice.len a
  let d ← rests.equal_loop0 { start := 0#usize, «end» := i } a b 0#i64
  let i1 ← core.hint.black_box d
  ct.open core.core.marker.CopyBool (i1 = 0#i64)

/-- [glaze_keygen::rests::direct]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.direct
  {W : Type} (WorkersInst : Workers W) (source : draws.Source)
  (seeds : Slice Std.U8) (asked : Slice Std.U32) (workers : W) :
  Result (core.result.Result rests.Direct pingo.Abort)
  := do
  let i := Slice.len asked
  let i1 ← 2#usize * i
  let r ← space Std.U32 i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let val1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 val asked
    let val2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 val1 asked
    let s := alloc.vec.Vec.deref val2
    let r1 ← rests.summed WorkersInst source seeds s workers
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let (sums, totals) := val3
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes))) sums
      let i2 := alloc.vec.Vec.len v
      let half ← i2 / 2#usize
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes))) sums
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          (Array Std.I64 256#usize)) v1 { «end» := half }
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes))) sums
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          (Array Std.I64 256#usize)) v2 { start := half }
      let b ← rests.equal s1 s2
      if b
      then
        let i3 := alloc.vec.Vec.len val2
        let made ← rests.ended source i3 sums totals
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes))) made.sums
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            (Array Std.I64 256#usize)) v3 { «end» := half }
        let v4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes))) made.sums
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            (Array Std.I64 256#usize)) v4 { start := half }
        let b1 ← rests.equal s3 s4
        if b1
        then
          let (v5, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
              256#usize (zeroize.Zeroize.Blanket
              I64.Insts.ZeroizeDefaultIsZeroes))) made.sums
          let v6 ← alloc.vec.Vec.truncate Global v5 half
          let z := deref_mut_back v6
          ok (core.result.Result.Ok { made with sums := z })
        else ok (core.result.Result.Err pingo.Abort.Own)
      else ok (core.result.Result.Err pingo.Abort.Own)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rests.Direct (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rests.Direct (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::once]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.once
  {W : Type} (WorkersInst : Workers W) (source : draws.Source)
  (seeds : Slice Std.U8) (asked : Slice Std.U32) (workers : W) :
  Result (core.result.Result rests.Direct pingo.Abort)
  := do
  let r ← rests.summed WorkersInst source seeds asked workers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (sums, totals) := val
    let i := Slice.len asked
    let d ← rests.ended source i sums totals
    ok (core.result.Result.Ok d)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rests.Direct (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::fits]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.fits
  (row : glaze.params.Row) (rest : glaze.key.Rest) : Result Bool := do
  let d ← glaze.params.derive row
  let r ← glaze.key.design row d rest
  core.result.Result.is_ok r

/-- [glaze_keygen::rests::passes]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.passes_loop.body
  (v : alloc.vec.Vec glaze.params.Row) (size : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.I64 256#usize)) (i : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some x =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze.params.Row) v x
    if r.signers = size
    then
      if good
      then
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze.params.Row) v x
        let good1 ← rests.fits r1 { x := v1, scale := i }
        ok (cont (iter1, good1))
      else ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [glaze_keygen::rests::passes]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.passes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec glaze.params.Row)
  (size : Std.Usize) (v1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (i : Std.I64) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => rests.passes_loop.body v size v1 i iter1 good1)
    (iter, good)

/-- [glaze_keygen::rests::passes]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.passes
  (class1 : class.Class) (size : Std.Usize)
  (rest : Slice (Array Std.I64 256#usize)) :
  Result Bool
  := do
  let v ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI64) rest
  let i ← class.Class.scale class1
  let i1 := alloc.vec.Vec.len class1.rows
  rests.passes_loop { start := 0#usize, «end» := i1 } class1.rows size v i true

/-- [glaze_keygen::rests::check_part]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.check_part_loop.body
  (class1 : class.Class) (asked : Slice Std.U32) (made : rests.Direct)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some x =>
    let i ← Slice.index_usize asked x
    let i1 ← sets.size i
    let s ← rests.Direct.rest made x
    let b ← rests.passes class1 i1 s
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err pingo.Abort.Own))

/-- [glaze_keygen::rests::check_part]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.check_part_loop
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (asked : Slice Std.U32) (made : rests.Direct) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  loop
    (fun iter1 => rests.check_part_loop.body class1 asked made iter1)
    iter

/-- [glaze_keygen::rests::check_part]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.check_part
  (class1 : class.Class) (asked : Slice Std.U32) (made : rests.Direct)
  (ends : (Std.Usize × Std.Usize)) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let (i, i1) := ends
  rests.check_part_loop { start := i, «end» := i1 } class1 asked made

/-- [glaze_keygen::rests::check]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.check_loop.body
  (class1 : class.Class) (asked : Slice Std.U32) (made : rests.Direct)
  (parts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec Std.Usize) (all : alloc.vec.Vec Unit)
  (refused : Option pingo.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Unit) × (Option pingo.Abort)) ((alloc.vec.Vec
    Unit) × (Option pingo.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, refused))
  | some «at» =>
    let (i, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        items «at»
    let (w, i1) ← core.mem.take core.default.DefaultUsize i
    let i2 := Slice.len asked
    let p ← rests.part i2 w parts
    let r ← rests.check_part class1 asked made p
    let (refused1, all1) ← rests.noted r all refused
    let items1 := index_mut_back i1
    ok (cont (iter1, items1, all1, refused1))

/-- [glaze_keygen::rests::check]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.check_loop
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (asked : Slice Std.U32) (made : rests.Direct) (parts : Std.Usize)
  (items : alloc.vec.Vec Std.Usize) (all : alloc.vec.Vec Unit)
  (refused : Option pingo.Abort) :
  Result ((alloc.vec.Vec Unit) × (Option pingo.Abort))
  := do
  loop
    (fun (iter1, items1, all1, refused1) => rests.check_loop.body class1 asked
      made parts iter1 items1 all1 refused1)
    (iter, items, all, refused)

/-- [glaze_keygen::rests::check]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.check
  {W : Type} (WorkersInst : Workers W) (class1 : class.Class)
  (asked : Slice Std.U32) (made : rests.Direct) (workers : W) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let i ← WorkersInst.count workers
  let parts ← part_count i
  let items ← rests.numbers parts
  let i1 := alloc.vec.Vec.len items
  let (all, refused) ←
    rests.check_loop { start := 0#usize, «end» := i1 } class1 asked made parts
      items (alloc.vec.Vec.new Unit) none
  let r ←
    match refused with
    | none => ok (core.result.Result.Ok all)
    | some first => ok (core.result.Result.Err first)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok ())
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::add]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.add_loop.body
  («from» : Array Std.U64 16#usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i ← Array.index_usize «to» c
    let i1 ← Array.index_usize «from» c
    let i2 ← lift (core.num.U64.wrapping_add i i1)
    let a ← Array.update «to» c i2
    ok (cont (iter1, a))

/-- [glaze_keygen::rests::add]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.add_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Array Std.U64 16#usize)
  («from» : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, to1) => rests.add_loop.body «from» iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::add]:
    Source: 'glaze/keygen/src/rests.rs' -/
@[reducible]
def _root_.glaze_keygen.rests.add
  («to» : Array Std.U64 16#usize) («from» : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  rests.add_loop { start := 0#usize, «end» := rests.SIDE } «to» «from»

/-- [glaze_keygen::rests::terms]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.terms_loop0.body
  (weights : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize weights j
    let i1 ← lift (IScalar.hcast .U64 i)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [glaze_keygen::rests::terms]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.terms_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => rests.terms_loop0.body weights iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::terms]: loop body 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.terms_loop1_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some down =>
    let i := alloc.vec.Vec.len out
    let i1 ← i - 1#usize
    let j ← i1 - down
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out j
    let i3 ← j - 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out
        i3
    let i5 ← lift (core.num.U64.wrapping_sub i2 i4)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out j
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [glaze_keygen::rests::terms]: loop 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.terms_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => rests.terms_loop1_loop0.body iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::terms]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.terms_loop1.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := alloc.vec.Vec.len out
    let i1 ← i - c
    let out1 ← rests.terms_loop1_loop0 { start := 0#usize, «end» := i1 } out
    ok (cont (iter1, out1))

/-- [glaze_keygen::rests::terms]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.terms_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => rests.terms_loop1.body iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::terms]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.terms
  (weights : Slice Std.I64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len weights
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len weights
  let out1 ← rests.terms_loop0 { start := 0#usize, «end» := i1 } weights out
  let i2 := alloc.vec.Vec.len out1
  rests.terms_loop1 { start := 1#usize, «end» := i2 } out1

/-- [glaze_keygen::rests::clear]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.clear_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some x =>
    let a := Array.repeat 16#usize 0#u64
    let s ← Slice.update table x a
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::clear]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.clear_loop
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, table1) => rests.clear_loop.body iter1 table1)
    (iter, table)

/-- [glaze_keygen::rests::clear]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.clear
  (table : Slice (Array Std.U64 16#usize)) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  let i := Slice.len table
  rests.clear_loop { start := 0#usize, «end» := i } table

/-- [glaze_keygen::rests::counts]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.counts_loop.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← sets.choose r a
    let sum1 ← sum + i
    let out1 ← alloc.vec.Vec.push out sum1
    ok (cont (iter1, out1, sum1))

/-- [glaze_keygen::rests::counts]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.counts_loop
  (iter : core.ops.range.Range Std.Usize) (r : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (sum : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1, sum1) => rests.counts_loop.body r iter1 out1 sum1)
    (iter, out, sum)

/-- [glaze_keygen::rests::counts]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.counts
  (r : Std.Usize) (m : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize m
  rests.counts_loop { start := 0#usize, «end» := m } r out 0#usize

/-- [glaze_keygen::rests::line]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.line_loop.body
  (lines : Slice (alloc.vec.Vec Std.Usize)) (n : Std.Usize) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) (left : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← set >>> p
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← n - p
      let i3 ← i2 - 1#usize
      let v ← Slice.index_usize lines i3
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          left
      let out1 ← out + i4
      let left1 ← left - 1#usize
      ok (cont (iter1, out1, left1))
    else ok (cont (iter1, out, left))

/-- [glaze_keygen::rests::line]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.line_loop
  (iter : core.ops.range.Range Std.Usize)
  (lines : Slice (alloc.vec.Vec Std.Usize)) (n : Std.Usize) (set : Std.U32)
  (out : Std.Usize) (left : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1, left1) => rests.line_loop.body lines n set iter1 out1
      left1)
    (iter, out, left)

/-- [glaze_keygen::rests::line]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.line
  (lines : Slice (alloc.vec.Vec Std.Usize)) (n : Std.Usize) (set : Std.U32)
  (a : Std.Usize) :
  Result Std.U32
  := do
  let out ←
    rests.line_loop { start := 0#usize, «end» := n } lines n set 0#usize a
  ok (UScalar.cast .U32 out)

/-- [glaze_keygen::rests::lines_of]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.lines_of_loop.body
  (lines : Slice (alloc.vec.Vec Std.Usize)) (n : Std.Usize)
  (sets1 : Slice Std.U32) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Slice.index_usize sets1 x
    let i1 ← rests.line lines n i a
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [glaze_keygen::rests::lines_of]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.lines_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (lines : Slice (alloc.vec.Vec Std.Usize)) (n : Std.Usize)
  (sets1 : Slice Std.U32) (a : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => rests.lines_of_loop.body lines n sets1 a iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::lines_of]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.lines_of
  (lines : Slice (alloc.vec.Vec Std.Usize)) (n : Std.Usize)
  (sets1 : Slice Std.U32) (a : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len sets1
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len sets1
  rests.lines_of_loop { start := 0#usize, «end» := i1 } lines n sets1 a out

/-- [glaze_keygen::rests::terms_of]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.terms_of_loop.body
  (table : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) table a
    let s := alloc.vec.Vec.deref v
    let v1 ← rests.terms s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [glaze_keygen::rests::terms_of]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.terms_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => rests.terms_of_loop.body table iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::terms_of]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.terms_of
  (class1 : class.Class) (size : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let table ← class.Class.table class1 size
  let i ← class.Class.m class1
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i
  let i1 := alloc.vec.Vec.len table
  rests.terms_of_loop { start := 0#usize, «end» := i1 } table out

/-- [glaze_keygen::rests::put]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.put_loop0_loop0.body
  («at» : Slice Std.U32) (drawn1 : Slice (Array Std.I16 16#usize))
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some c =>
    let a ← Slice.index_usize drawn1 x
    let i ← Array.index_usize a c
    let i1 ← Slice.index_usize «at» x
    let i2 ← lift (UScalar.cast .Usize i1)
    let (a1, index_mut_back) ← Slice.index_mut_usize table i2
    let i3 ← lift (IScalar.hcast .U64 i)
    let a2 ← Array.update a1 c i3
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::put]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.put_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.U32)
  (drawn1 : Slice (Array Std.I16 16#usize))
  (table : Slice (Array Std.U64 16#usize)) (x : Std.Usize) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, table1) => rests.put_loop0_loop0.body «at» drawn1 x iter1
      table1)
    (iter, table)

/-- [glaze_keygen::rests::put]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.put_loop0.body
  («at» : Slice Std.U32) (drawn1 : Slice (Array Std.I16 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some x =>
    let table1 ←
      rests.put_loop0_loop0 { start := 0#usize, «end» := rests.SIDE } «at»
        drawn1 table x
    ok (cont (iter1, table1))

/-- [glaze_keygen::rests::put]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.put_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.U32)
  (drawn1 : Slice (Array Std.I16 16#usize))
  (table : Slice (Array Std.U64 16#usize)) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, table1) => rests.put_loop0.body «at» drawn1 iter1 table1)
    (iter, table)

/-- [glaze_keygen::rests::put]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.put
  («at» : Slice Std.U32) (drawn1 : Slice (Array Std.I16 16#usize))
  (table : Slice (Array Std.U64 16#usize)) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  let i := Slice.len «at»
  rests.put_loop0 { start := 0#usize, «end» := i } «at» drawn1 table

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::new]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.new_loop0.body
  (class1 : class.Class) (iter : core.ops.range.Range Std.Usize)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lines)
  | some r =>
    let i ← class.Class.m class1
    let v ← rests.counts r i
    let lines1 ← alloc.vec.Vec.push lines v
    ok (cont (iter1, lines1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::new]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.new_loop0
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, lines1) => rests.Tables.new_loop0.body class1 iter1 lines1)
    (iter, lines)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::new]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.new_loop1.body
  (levels : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some a =>
    let s := alloc.vec.Vec.deref lines
    let v ← Slice.index_usize levels a
    let s1 := alloc.vec.Vec.deref v
    let v1 ← rests.lines_of s n s1 a
    let at1 ← alloc.vec.Vec.push «at» v1
    ok (cont (iter1, at1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::new]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (levels : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  («at» : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, at1) => rests.Tables.new_loop1.body levels n lines iter1 at1)
    (iter, «at»)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::new]: loop body 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.new_loop2.body
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))) (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done terms)
  | some x =>
    let i ←
      class.Class.n
        { list := l, rows := v, sizes := v1, levels := v2, centre := o }
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        x
    let i2 ← i - i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        x
    let v3 ←
      rests.terms_of
        { list := l, rows := v, sizes := v1, levels := v2, centre := o } i3
    let terms1 ← alloc.vec.Vec.push terms (i2, v3)
    ok (cont (iter1, terms1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::new]: loop 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.new_loop2
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (v : alloc.vec.Vec glaze.params.Row) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize))
  (terms : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  loop
    (fun (iter1, terms1) => rests.Tables.new_loop2.body l v v1 v2 o iter1
      terms1)
    (iter, terms)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::new]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.new
  (class1 : class.Class) (levels : Slice (alloc.vec.Vec Std.U32)) :
  Result rests.Tables
  := do
  let i ← class.Class.n class1
  let n ← i - 1#usize
  let i1 ← n + 1#usize
  let lines := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.Usize) i1
  let i2 ← n + 1#usize
  let lines1 ←
    rests.Tables.new_loop0 { start := 0#usize, «end» := i2 } class1 lines
  let i3 := Slice.len levels
  let «at» := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i3
  let i4 := alloc.vec.Vec.len class1.sizes
  let terms :=
    alloc.vec.Vec.with_capacity (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec
      Std.U64))) i4
  let i5 := Slice.len levels
  let at1 ←
    rests.Tables.new_loop1 { start := 0#usize, «end» := i5 } levels n lines1
      «at»
  let i6 := alloc.vec.Vec.len class1.sizes
  let terms1 ←
    rests.Tables.new_loop2 { start := 0#usize, «end» := i6 } class1.list
      class1.rows class1.sizes class1.levels class1.centre terms
  ok { n, lines := lines1, «at» := at1, terms := terms1 }

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pair]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.pair_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize)) × (Slice (Array Std.U64 16#usize)) × Bool) ((Slice (Array
    Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (more, fewer))
  | some x =>
    if to_more
    then
      let (a, index_mut_back) ← Slice.index_mut_usize more x
      let a1 ← Slice.index_usize fewer x
      let a2 ← rests.add a a1
      let s := index_mut_back a2
      ok (cont (iter1, s, fewer, true))
    else
      let (a, index_mut_back) ← Slice.index_mut_usize fewer x
      let a1 ← Slice.index_usize more x
      let a2 ← rests.add a a1
      let s := index_mut_back a2
      ok (cont (iter1, more, s, false))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pair]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.pair_loop0
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result ((Slice (Array Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize)))
  := do
  loop
    (fun (iter1, more1, fewer1, to_more1) => rests.Tables.pair_loop0.body iter1
      more1 fewer1 to_more1)
    (iter, more, fewer, to_more)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pair]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.pair_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize)) × (Slice (Array Std.U64 16#usize)) × Bool) ((Slice (Array
    Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (more, fewer))
  | some x =>
    if to_more
    then
      let (a, index_mut_back) ← Slice.index_mut_usize more x
      let a1 ← Slice.index_usize fewer x
      let a2 ← rests.add a a1
      let s := index_mut_back a2
      ok (cont (iter1, s, fewer, true))
    else
      let (a, index_mut_back) ← Slice.index_mut_usize fewer x
      let a1 ← Slice.index_usize more x
      let a2 ← rests.add a a1
      let s := index_mut_back a2
      ok (cont (iter1, more, s, false))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pair]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.pair_loop1
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result ((Slice (Array Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize)))
  := do
  loop
    (fun (iter1, more1, fewer1, to_more1) => rests.Tables.pair_loop1.body iter1
      more1 fewer1 to_more1)
    (iter, more, fewer, to_more)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pair]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.pair
  (self : rests.Tables) (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (r : Std.Usize) (a : Std.Usize)
  (to_more : Bool) :
  Result ((Slice (Array Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize)))
  := do
  if a > r
  then
    let i := Slice.len fewer
    rests.Tables.pair_loop0 { start := 0#usize, «end» := i } more fewer to_more
  else
    if a = 1#usize
    then
      let i := Slice.len fewer
      rests.Tables.pair_loop1 { start := 0#usize, «end» := i } more fewer
        to_more
    else
      let i ← r - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lines i
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          a
      let ((more_without, more_with), split_at_mut_back) ←
        core.slice.Slice.split_at_mut more i1
      let i2 ← r - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lines i2
      let i3 ← a - 1#usize
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v1 i3
      let ((fewer_without, fewer_with), split_at_mut_back1) ←
        core.slice.Slice.split_at_mut fewer i4
      let i5 ← r - 1#usize
      let (more_without1, fewer_without1) ←
        rests.Tables.pair self more_without fewer_without i5 a to_more
      let i6 ← r - 1#usize
      let i7 ← a - 1#usize
      let (more_with1, fewer_with1) ←
        rests.Tables.pair self more_with fewer_with i6 i7 to_more
      let more1 := split_at_mut_back (more_without1, more_with1)
      let fewer1 := split_at_mut_back1 (fewer_without1, fewer_with1)
      ok (more1, fewer1)
partial_fixpoint

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::sum]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.sum
  (self : rests.Tables) (table : Slice (Array Std.U64 16#usize))
  (r : Std.Usize) (a : Std.Usize) (down : Bool) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  if r > 0#usize
  then
    if a > 0#usize
    then
      let i ← r - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lines i
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          a
      let ((without, «with»), split_at_mut_back) ←
        core.slice.Slice.split_at_mut table i1
      let i2 ← r - 1#usize
      let (without1, with1) ←
        rests.Tables.pair self without «with» i2 a (¬ down)
      let i3 ← r - 1#usize
      let without2 ← rests.Tables.sum self without1 i3 a down
      let i4 ← r - 1#usize
      let i5 ← a - 1#usize
      let with2 ← rests.Tables.sum self with1 i4 i5 down
      ok (split_at_mut_back (without2, with2))
    else ok table
  else ok table
partial_fixpoint

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::weigh]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.weigh_loop0.body
  («from» : Slice (Array Std.U64 16#usize)) (terms : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let a ← Slice.index_usize «to» 0#usize
    let i ← Array.index_usize a c
    let i1 ← Slice.index_usize terms 0#usize
    let a1 ← Slice.index_usize «from» 0#usize
    let i2 ← Array.index_usize a1 c
    let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U64.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» 0#usize
    let a3 ← Array.update a2 c i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::weigh]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.weigh_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U64 16#usize))
  («from» : Slice (Array Std.U64 16#usize)) (terms : Slice Std.U64) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, to1) => rests.Tables.weigh_loop0.body «from» terms iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::weigh]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.weigh_loop1.body
  («from» : Slice (Array Std.U64 16#usize)) (terms : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let a ← Slice.index_usize «to» 0#usize
    let i ← Array.index_usize a c
    let i1 ← Slice.index_usize terms 0#usize
    let a1 ← Slice.index_usize «from» 0#usize
    let i2 ← Array.index_usize a1 c
    let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U64.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» 0#usize
    let a3 ← Array.update a2 c i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::weigh]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.weigh_loop1
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U64 16#usize))
  («from» : Slice (Array Std.U64 16#usize)) (terms : Slice Std.U64) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, to1) => rests.Tables.weigh_loop1.body «from» terms iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::weigh]: loop body 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.weigh_loop2.body
  («from» : Slice (Array Std.U64 16#usize)) (terms : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let a ← Slice.index_usize «to» 0#usize
    let i ← Array.index_usize a c
    let i1 ← Slice.index_usize terms 0#usize
    let a1 ← Slice.index_usize «from» 0#usize
    let i2 ← Array.index_usize a1 c
    let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U64.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» 0#usize
    let a3 ← Array.update a2 c i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::weigh]: loop 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.weigh_loop2
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U64 16#usize))
  («from» : Slice (Array Std.U64 16#usize)) (terms : Slice Std.U64) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, to1) => rests.Tables.weigh_loop2.body «from» terms iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::weigh]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.weigh
  (self : rests.Tables) («to» : Slice (Array Std.U64 16#usize))
  («from» : Slice (Array Std.U64 16#usize)) (r : Std.Usize) (e : Std.Usize)
  (a : Std.Usize) (terms : Slice Std.U64) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  if r = 0#usize
  then
    rests.Tables.weigh_loop0 { start := 0#usize, «end» := rests.SIDE } «to»
      «from» terms
  else
    if e = 0#usize
    then
      rests.Tables.weigh_loop1 { start := 0#usize, «end» := rests.SIDE } «to»
        «from» terms
    else
      if a = 0#usize
      then
        rests.Tables.weigh_loop2 { start := 0#usize, «end» := rests.SIDE } «to»
          «from» terms
      else
        let i ← r - 1#usize
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) self.lines i
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v e
        let ((without, «with»), split_at_mut_back) ←
          core.slice.Slice.split_at_mut «to» i1
        let i2 ← r - 1#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) self.lines i2
        let cut ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v1 a
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64
            16#usize)) «from» { «end» := cut }
        let i3 ← r - 1#usize
        let without1 ← rests.Tables.weigh self without s i3 e a terms
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U64
            16#usize)) «from» { start := cut }
        let i4 ← r - 1#usize
        let i5 ← e - 1#usize
        let i6 ← a - 1#usize
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) terms
            { start := 1#usize }
        let with1 ← rests.Tables.weigh self «with» s1 i4 i5 i6 s2
        ok (split_at_mut_back (without1, with1))
partial_fixpoint

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::rests]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.rests_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (idle : Std.Usize)
  (sums : Slice (Array Std.U64 16#usize)) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rests1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rests1)
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v idle
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 h
    let i1 ← lift (UScalar.cast .Usize i)
    let a ← Slice.index_usize sums i1
    let i2 ← Array.index_usize a c
    let i3 ← rests.rounded i2
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        rests1
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 16#usize)) v2 h
    let i4 ← lift (IScalar.cast .I32 i3)
    let a2 ← Array.update a1 c i4
    let v3 := index_mut_back a2
    let z := deref_mut_back v3
    ok (cont (iter1, z))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::rests]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.rests_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (idle : Std.Usize)
  (sums : Slice (Array Std.U64 16#usize))
  (rests1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))
  (h : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))
  := do
  loop
    (fun (iter1, rests2) => rests.Tables.rests_loop0_loop0.body v idle sums h
      iter1 rests2)
    (iter, rests1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::rests]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.rests_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (idle : Std.Usize)
  (sums : Slice (Array Std.U64 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (rests1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rests1)
  | some h =>
    let rests2 ←
      rests.Tables.rests_loop0_loop0 { start := 0#usize, «end» := rests.SIDE }
        v idle sums rests1 h
    ok (cont (iter1, rests2))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::rests]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.rests_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (idle : Std.Usize)
  (sums : Slice (Array Std.U64 16#usize))
  (rests1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))
  := do
  loop
    (fun (iter1, rests2) => rests.Tables.rests_loop0.body v idle sums iter1
      rests2)
    (iter, rests1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::rests]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.rests
  (self : rests.Tables) (idle : Std.Usize)
  (sums : Slice (Array Std.U64 16#usize)) :
  Result ((core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
    16#usize))) pingo.Abort) × (Slice (Array Std.U64 16#usize)))
  := do
  let sums1 ← rests.Tables.sum self sums self.n idle true
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) self.at idle
  let i := alloc.vec.Vec.len v
  let a := Array.repeat 16#usize 0#i32
  let r ←
    room (core.clone.CloneArray 16#usize core.clone.CloneI32)
      (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes)) i a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) self.at idle
    let i1 := alloc.vec.Vec.len v1
    let rests1 ←
      rests.Tables.rests_loop0 { start := 0#usize, «end» := i1 } self.at idle
        sums1 val
    ok (core.result.Result.Ok rests1, sums1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))
        (core.convert.FromSame pingo.Abort) residual
    ok (r1, sums1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::level]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.level_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (a : Std.Usize)
  (drawn1 : Slice (Array Std.I16 16#usize))
  (iter : core.ops.range.Range Std.Usize) (next : Slice Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    (Slice (Array Std.U64 16#usize))) ((Slice Std.Usize) × (Slice (Array
    Std.U64 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (next, table))
  | some w =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v a
    let i := alloc.vec.Vec.len v1
    let i1 := Slice.len next
    let («from», «to») ← rests.part i w i1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := «from», «end» := «to» }
    let i2 ← Slice.index_usize next w
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I16
        16#usize)) drawn1 { start := i2 }
    let table1 ← rests.put s s1 table
    let i3 ← «to» - «from»
    let i4 ← Slice.index_usize next w
    let i5 ← i4 + i3
    let s2 ← Slice.update next w i5
    ok (cont (iter1, s2, table1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::level]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.level_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (a : Std.Usize)
  (drawn1 : Slice (Array Std.I16 16#usize)) (next : Slice Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result ((Slice Std.Usize) × (Slice (Array Std.U64 16#usize)))
  := do
  loop
    (fun (iter1, next1, table1) => rests.Tables.level_loop0.body v a drawn1
      iter1 next1 table1)
    (iter, next, table)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::level]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.level_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (a : Std.Usize) (table : Slice (Array Std.U64 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))))
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    16#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some x =>
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))) v3 x
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) z
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) v2 x
    let (_, v5) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) v2 x
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v5 a
    let s1 := alloc.vec.Vec.deref v6
    let s2 ←
      rests.Tables.weigh { n := i, lines := v, «at» := v1, terms := v2 } s
        table i i1 a s1
    let v7 := deref_mut_back1 s2
    let z1 := deref_mut_back v7
    let v8 := index_mut_back z1
    ok (cont (iter1, v8))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::level]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.level_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (a : Std.Usize)
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize)))) (table : Slice (Array Std.U64 16#usize)) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    16#usize))))
  := do
  loop
    (fun (iter1, v4) => rests.Tables.level_loop1.body i v v1 v2 a table iter1
      v4)
    (iter, v3)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::level]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.level
  (self : rests.Tables) (a : Std.Usize)
  (drawn1 : Slice (Array Std.I16 16#usize)) (next : Slice Std.Usize)
  (memory : rests.Memory) :
  Result ((Slice Std.Usize) × rests.Memory)
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) memory.level
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.lines self.n
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1 a
  let (table, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U64 16#usize)) v { «end» := i }
  let table1 ← rests.clear table
  let i1 := Slice.len next
  let (next1, table2) ←
    rests.Tables.level_loop0 { start := 0#usize, «end» := i1 } self.at a drawn1
      next table1
  let table3 ← rests.Tables.sum self table2 self.n a false
  let i2 := alloc.vec.Vec.len memory.sums
  let v2 ←
    rests.Tables.level_loop1 { start := 0#usize, «end» := i2 } self.n
      self.lines self.at self.terms a memory.sums table3
  let v3 := index_mut_back table3
  let z := deref_mut_back v3
  ok (next1, { level := z, sums := v2 })

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pass]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.pass_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))))
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    16#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))) v x
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) z
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ← rests.clear s
    let v2 := deref_mut_back1 s1
    let z1 := deref_mut_back v2
    let v3 := index_mut_back z1
    ok (cont (iter1, v3))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pass]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.pass_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize)))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    16#usize))))
  := do
  loop
    (fun (iter1, v1) => rests.Tables.pass_loop0.body iter1 v1)
    (iter, v)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pass]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.pass_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (drawn1 : Slice (Array Std.I16 16#usize))
  (iter : core.ops.range.Range Std.Usize) (memory : rests.Memory)
  (next : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rests.Memory ×
    (alloc.vec.Vec Std.Usize)) rests.Memory)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done memory)
  | some a =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
    let (s1, memory1) ←
      rests.Tables.level { n := i, lines := v, «at» := v1, terms := v2 } a
        drawn1 s memory
    let next1 := deref_mut_back s1
    ok (cont (iter1, memory1, next1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pass]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.pass_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (drawn1 : Slice (Array Std.I16 16#usize)) (memory : rests.Memory)
  (next : alloc.vec.Vec Std.Usize) :
  Result rests.Memory
  := do
  loop
    (fun (iter1, memory1, next1) => rests.Tables.pass_loop1.body i v v1 v2
      drawn1 iter1 memory1 next1)
    (iter, memory, next)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pass]: loop body 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.pass_loop2.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize))))
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
  16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
    16#usize))))) ((core.result.Result (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize)))) pingo.Abort) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, v3))
  | some x =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) v2 x
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))) v3 x
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) z
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let (r, s1) ←
      rests.Tables.rests { n := i, lines := v, «at» := v1, terms := v2 } i1 s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      let v5 := deref_mut_back1 s1
      let z1 := deref_mut_back v5
      let v6 := index_mut_back z1
      ok (cont (iter1, v6, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
          16#usize)))) (core.convert.FromSame pingo.Abort) residual
      let v5 := deref_mut_back1 s1
      let z1 := deref_mut_back v5
      let v6 := index_mut_back z1
      ok (done (r1, v6))

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pass]: loop 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.pass_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize))))
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
  16#usize)))) :
  Result ((core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I32 16#usize)))) pingo.Abort) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))))
  := do
  loop
    (fun (iter1, v4, out1) => rests.Tables.pass_loop2.body i v v1 v2 iter1 v4
      out1)
    (iter, v3, out)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::pass]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.pass
  (self : rests.Tables) (drawn1 : Slice (Array Std.I16 16#usize))
  (starts : Slice Std.Usize) (memory : rests.Memory) :
  Result ((core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I32 16#usize)))) pingo.Abort) × rests.Memory)
  := do
  let i := alloc.vec.Vec.len memory.sums
  let v ← rests.Tables.pass_loop0 { start := 0#usize, «end» := i } memory.sums
  let next ← alloc.slice.Slice.to_vec core.clone.CloneUsize starts
  let i1 := alloc.vec.Vec.len self.at
  let memory1 ←
    rests.Tables.pass_loop1 { start := 0#usize, «end» := i1 } self.n 
      self.lines self.at self.terms drawn1 { memory with sums := v } next
  let i2 := alloc.vec.Vec.len memory1.sums
  let out :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec (Array
      Std.I32 16#usize))) i2
  let i3 := alloc.vec.Vec.len memory1.sums
  let (r, v1) ←
    rests.Tables.pass_loop2 { start := 0#usize, «end» := i3 } self.n 
      self.lines self.at self.terms memory1.sums out
  ok (r, { memory1 with sums := v1 })

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::memory]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.memory_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (level : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))))
    (core.result.Result rests.Memory pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok { level, sums }))
  | some x =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v i
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) v1 x
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i1
    let a := Array.repeat 16#usize 0#u64
    let r ←
      room (core.clone.CloneArray 16#usize core.clone.CloneU64)
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) i2 a
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let sums1 ← alloc.vec.Vec.push sums val
      ok (cont (iter1, sums1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          rests.Memory (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::memory]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.memory_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (level : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
  16#usize)))) :
  Result (core.result.Result rests.Memory pingo.Abort)
  := do
  loop
    (fun (iter1, sums1) => rests.Tables.memory_loop.body i v v1 level iter1
      sums1)
    (iter, sums)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::memory]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.memory
  (self : rests.Tables) :
  Result (core.result.Result rests.Memory pingo.Abort)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.lines self.n
  let i := alloc.vec.Vec.len self.at
  let i1 ← i - 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i1
  let a := Array.repeat 16#usize 0#u64
  let r ←
    room (core.clone.CloneArray 16#usize core.clone.CloneU64)
      (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) i2 a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 := alloc.vec.Vec.len self.terms
    let sums :=
      alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec (Array
        Std.U64 16#usize))) i3
    let i4 := alloc.vec.Vec.len self.terms
    rests.Tables.memory_loop { start := 0#usize, «end» := i4 } self.n
      self.lines self.terms val sums
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rests.Memory (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::passes]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.Tables.passes_loop.body
  (self : rests.Tables) (starts : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (groups : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
  16#usize))))
  (out : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I32 16#usize))))) (memory : rests.Memory) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) ×
    (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I32 16#usize))))) × rests.Memory) (core.result.Result (alloc.vec.Vec
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
    16#usize))))) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some s =>
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) groups s
    let (group, z1) ←
      core.mem.take (zeroize.Zeroizing.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.I16 16#usize))
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes))))
        z
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes)))
        group
    let s1 := alloc.vec.Vec.deref v
    let (r, memory1) ← rests.Tables.pass self s1 starts memory
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      let groups1 := index_mut_back z1
      ok (cont (iter1, groups1, out1, memory1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
          (Array Std.I32 16#usize))))) (core.convert.FromSame pingo.Abort)
          residual
      ok (done r1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::passes]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.Tables.passes_loop
  (iter : core.ops.range.Range Std.Usize) (self : rests.Tables)
  (groups : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
  16#usize)))) (starts : Slice Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I32 16#usize))))) (memory : rests.Memory) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize))))) pingo.Abort)
  := do
  loop
    (fun (iter1, groups1, out1, memory1) => rests.Tables.passes_loop.body self
      starts iter1 groups1 out1 memory1)
    (iter, groups, out, memory)

/-- [glaze_keygen::rests::{glaze_keygen::rests::Tables}::passes]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.Tables.passes
  (self : rests.Tables)
  (groups : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
  16#usize)))) (starts : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize))))) pingo.Abort)
  := do
  let i := alloc.vec.Vec.len groups
  let out :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (zeroize.Zeroizing
      (alloc.vec.Vec (Array Std.I32 16#usize)))) i
  let b ← alloc.vec.Vec.is_empty Global groups
  if b
  then ok (core.result.Result.Ok out)
  else
    let r ← rests.Tables.memory self
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 := alloc.vec.Vec.len groups
      rests.Tables.passes_loop { start := 0#usize, «end» := i1 } self groups
        starts out val
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
        Std.I32 16#usize))))) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::rest]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.All.rest_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I32 16#usize))))) (x : Std.Usize) (h : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize))))) v s
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))) v1 x
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) z
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        16#usize)) v2 h
    let i ← Array.index_usize a c
    let i1 ← s * rests.SIDE
    let i2 ← i1 / 256#usize
    let i3 ← s * rests.SIDE
    let i4 ← i3 % 256#usize
    let i5 ← i4 + c
    let (a1, index_mut_back) ← Slice.index_mut_usize out i2
    let i6 ← lift (IScalar.cast .I64 i)
    let a2 ← Array.update a1 i5 i6
    let s1 := index_mut_back a2
    ok (cont (iter1, s1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::rest]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.All.rest_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I32 16#usize))))) (x : Std.Usize) (h : Std.Usize)
  (out : Slice (Array Std.I64 256#usize)) (s : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => rests.All.rest_loop0_loop0.body v x h s iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::rest]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.All.rest_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I32 16#usize))))) (x : Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let out1 ←
      rests.All.rest_loop0_loop0 { start := 0#usize, «end» := rests.SIDE } v x
        h out s
    ok (cont (iter1, out1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::rest]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.All.rest_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I32 16#usize))))) (x : Std.Usize) (h : Std.Usize)
  (out : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => rests.All.rest_loop0.body v x h iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::rest]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.All.rest
  (self : rests.All) (x : Std.Usize) (h : Std.Usize)
  (out : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := alloc.vec.Vec.len self.slices
  rests.All.rest_loop0 { start := 0#usize, «end» := i } self.slices x h out

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check_size]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.All.check_size_loop.body
  (self : rests.All) (class1 : class.Class) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rest : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), rest))
  | some h =>
    let rest1 ← rests.All.rest self x h rest
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        class1.sizes x
    let b ← rests.passes class1 i rest1
    if b
    then ok (cont (iter1, rest1))
    else ok (done (core.result.Result.Err pingo.Abort.Own, rest1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check_size]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.All.check_size_loop
  (iter : core.ops.range.Range Std.Usize) (self : rests.All)
  (class1 : class.Class) (x : Std.Usize)
  (rest : Slice (Array Std.I64 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.I64
    256#usize)))
  := do
  loop
    (fun (iter1, rest1) => rests.All.check_size_loop.body self class1 x iter1
      rest1)
    (iter, rest)

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check_size]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.All.check_size
  (self : rests.All) (class1 : class.Class) (x : Std.Usize)
  (ends : (Std.Usize × Std.Usize)) (rest : Slice (Array Std.I64 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.I64
    256#usize)))
  := do
  let (i, i1) := ends
  rests.All.check_size_loop { start := i, «end» := i1 } self class1 x rest

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check_part]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.All.check_part_loop.body
  (self : rests.All) (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (w : Std.Usize) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rest : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (core.result.Result Unit
    pingo.Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok ()))
  | some x =>
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))))
        self.slices 0#usize
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))) v3 x
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) z
    let i := alloc.vec.Vec.len v4
    let p ← rests.part i w parts
    let (v5, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        rest
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
    let (r, s1) ←
      rests.All.check_size self
        { list := l, rows := v, sizes := v1, levels := v2, centre := o } x p s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v6 := deref_mut_back1 s1
      let rest1 := deref_mut_back v6
      ok (cont (iter1, rest1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check_part]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.All.check_part_loop
  (iter : core.ops.range.Range Std.Usize) (self : rests.All)
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (w : Std.Usize) (parts : Std.Usize)
  (rest : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  loop
    (fun (iter1, rest1) => rests.All.check_part_loop.body self l v v1 v2 o w
      parts iter1 rest1)
    (iter, rest)

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check_part]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.All.check_part
  (self : rests.All) (class1 : class.Class) (w : Std.Usize) (parts : Std.Usize)
  :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let i ← class.Class.polys class1
  let a := Array.repeat 256#usize 0#i64
  let r ←
    room (core.clone.CloneArray 256#usize core.clone.CloneI64)
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) i a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := alloc.vec.Vec.len class1.sizes
    rests.All.check_part_loop { start := 0#usize, «end» := i1 } self
      class1.list class1.rows class1.sizes class1.levels class1.centre w parts
      val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.All.check_loop.body
  (self : rests.All) (class1 : class.Class) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (items : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec Unit) (refused : Option pingo.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Unit) × (Option pingo.Abort)) ((alloc.vec.Vec
    Unit) × (Option pingo.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, refused))
  | some «at» =>
    let (i, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        items «at»
    let (w, i1) ← core.mem.take core.default.DefaultUsize i
    let r ← rests.All.check_part self class1 w parts
    let (refused1, all1) ← rests.noted r all refused
    let items1 := index_mut_back i1
    ok (cont (iter1, items1, all1, refused1))

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.All.check_loop
  (iter : core.ops.range.Range Std.Usize) (self : rests.All)
  (class1 : class.Class) (parts : Std.Usize) (items : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec Unit) (refused : Option pingo.Abort) :
  Result ((alloc.vec.Vec Unit) × (Option pingo.Abort))
  := do
  loop
    (fun (iter1, items1, all1, refused1) => rests.All.check_loop.body self
      class1 parts iter1 items1 all1 refused1)
    (iter, items, all, refused)

/-- [glaze_keygen::rests::{glaze_keygen::rests::All}::check]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.All.check
  {W : Type} (WorkersInst : Workers W) (self : rests.All)
  (class1 : class.Class) (workers : W) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let i ← WorkersInst.count workers
  let parts ← part_count i
  let items ← rests.numbers parts
  let i1 := alloc.vec.Vec.len items
  let (all, refused) ←
    rests.All.check_loop { start := 0#usize, «end» := i1 } self class1 parts
      items (alloc.vec.Vec.new Unit) none
  let r ←
    match refused with
    | none => ok (core.result.Result.Ok all)
    | some first => ok (core.result.Result.Err first)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok ())
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::rests::regroup]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.regroup_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (run1 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
  16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
    16#usize))))) ((Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
    16#usize)))) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I16 16#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, run1))
  | some s =>
    let (z, index_mut_back) ← Slice.index_mut_usize kept s
    let (z1, z2) ←
      core.mem.take (zeroize.Zeroizing.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.I16 16#usize))
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes))))
        z
    let run2 ← alloc.vec.Vec.push run1 z1
    let s1 := index_mut_back z2
    ok (cont (iter1, s1, run2))

/-- [glaze_keygen::rests::regroup]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.regroup_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (run1 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
  16#usize)))) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
    × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
    16#usize)))))
  := do
  loop
    (fun (iter1, kept1, run2) => rests.regroup_loop0_loop0.body iter1 kept1
      run2)
    (iter, kept, run1)

/-- [glaze_keygen::rests::regroup]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.regroup_loop0.body
  (parts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (runs : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I16 16#usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) ×
    (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I16 16#usize)))))) ((alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I16 16#usize))))) × (Slice (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I16 16#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (runs, kept))
  | some w =>
    let i := Slice.len kept
    let («from», «to») ← rests.part i w parts
    let i1 ← «to» - «from»
    let run1 :=
      alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec (Array
        Std.I16 16#usize))) i1
    let (kept1, run2) ←
      rests.regroup_loop0_loop0 { start := «from», «end» := «to» } kept run1
    let runs1 ← alloc.vec.Vec.push runs run2
    ok (cont (iter1, kept1, runs1))

/-- [glaze_keygen::rests::regroup]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.regroup_loop0
  (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (parts : Std.Usize)
  (runs : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
  Std.I16 16#usize))))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I16 16#usize))))) × (Slice (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I16 16#usize)))))
  := do
  loop
    (fun (iter1, kept1, runs1) => rests.regroup_loop0.body parts iter1 kept1
      runs1)
    (iter, kept, runs)

/-- [glaze_keygen::rests::regroup]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.regroup
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (parts : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I16 16#usize))))) × (Slice (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I16 16#usize)))))
  := do
  let runs :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (zeroize.Zeroizing
      (alloc.vec.Vec (Array Std.I16 16#usize)))) parts
  rests.regroup_loop0 { start := 0#usize, «end» := parts } kept parts runs

/-- [glaze_keygen::rests::blocks]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.blocks_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
  16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
    (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I16 16#usize)))) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some _ =>
    let a := Array.repeat 16#usize 0#i16
    let r ←
      room (core.clone.CloneArray 16#usize core.clone.CloneI16)
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) count a
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
          16#usize)))) (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_keygen::rests::blocks]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.blocks_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
  16#usize)))) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I16 16#usize)))) pingo.Abort)
  := do
  loop
    (fun (iter1, out1) => rests.blocks_loop.body count iter1 out1)
    (iter, out)

/-- [glaze_keygen::rests::blocks]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.blocks
  (groups : Std.Usize) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I16 16#usize)))) pingo.Abort)
  := do
  let out :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec (Array
      Std.I16 16#usize))) groups
  rests.blocks_loop { start := 0#usize, «end» := groups } count out

/-- [glaze_keygen::rests::shorten]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.shorten_loop0_loop0.body
  (polys : Std.Usize) (s : Std.Usize)
  (drawn1 : Slice (Array Std.I32 256#usize)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I16 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I16
    16#usize))) (Slice (Array Std.I16 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i ← polys * x
    let i1 ← s * rests.SIDE
    let i2 ← i1 / 256#usize
    let i3 ← i + i2
    let i4 ← s * rests.SIDE
    let i5 ← i4 % 256#usize
    let i6 ← i5 + c
    let a ← Slice.index_usize drawn1 i3
    let i7 ← Array.index_usize a i6
    let (a1, index_mut_back) ← Slice.index_mut_usize «to» x
    let i8 ← lift (IScalar.cast .I16 i7)
    let a2 ← Array.update a1 c i8
    let s1 := index_mut_back a2
    ok (cont (iter1, s1))

/-- [glaze_keygen::rests::shorten]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.shorten_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (polys : Std.Usize) (s : Std.Usize)
  (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I16 16#usize)) (x : Std.Usize) :
  Result (Slice (Array Std.I16 16#usize))
  := do
  loop
    (fun (iter1, to1) => rests.shorten_loop0_loop0.body polys s drawn1 x iter1
      to1)
    (iter, «to»)

/-- [glaze_keygen::rests::shorten]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.shorten_loop0.body
  (polys : Std.Usize) (s : Std.Usize)
  (drawn1 : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I16 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I16
    16#usize))) (Slice (Array Std.I16 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some x =>
    let to1 ←
      rests.shorten_loop0_loop0 { start := 0#usize, «end» := rests.SIDE } polys
        s drawn1 «to» x
    ok (cont (iter1, to1))

/-- [glaze_keygen::rests::shorten]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.shorten_loop0
  (iter : core.ops.range.Range Std.Usize) (polys : Std.Usize) (s : Std.Usize)
  (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I16 16#usize)) :
  Result (Slice (Array Std.I16 16#usize))
  := do
  loop
    (fun (iter1, to1) => rests.shorten_loop0.body polys s drawn1 iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::rests::shorten]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.shorten
  (polys : Std.Usize) (s : Std.Usize)
  (drawn1 : Slice (Array Std.I32 256#usize))
  («to» : Slice (Array Std.I16 16#usize)) :
  Result (Slice (Array Std.I16 16#usize))
  := do
  let i := Slice.len «to»
  rests.shorten_loop0 { start := 0#usize, «end» := i } polys s drawn1 «to»

/-- [glaze_keygen::rests::keep]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.keep_loop.body
  (polys : Std.Usize) (drawn1 : Slice (Array Std.I32 256#usize))
  («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))) (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some s =>
    let (z, index_mut_back) ← Slice.index_mut_usize kept s
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes))) z
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I16 16#usize)) v { start := «from», «end» := «to» }
    let s2 ← rests.shorten polys s drawn1 s1
    let v1 := index_mut_back1 s2
    let z1 := deref_mut_back v1
    let s3 := index_mut_back z1
    ok (cont (iter1, s3))

/-- [glaze_keygen::rests::keep]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.keep_loop
  (iter : core.ops.range.Range Std.Usize) (polys : Std.Usize)
  (drawn1 : Slice (Array Std.I32 256#usize))
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  := do
  loop
    (fun (iter1, kept1) => rests.keep_loop.body polys drawn1 «from» «to» iter1
      kept1)
    (iter, kept)

/-- [glaze_keygen::rests::keep]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.keep
  (polys : Std.Usize) (drawn1 : Slice (Array Std.I32 256#usize))
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  := do
  let i := Slice.len kept
  rests.keep_loop { start := 0#usize, «end» := i } polys drawn1 kept «from»
    «to»

/-- [glaze_keygen::rests::kept_level]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.kept_level_loop.body
  (source : draws.Source) (seeds : Slice Std.U8) (plan : rests.Plan)
  (a : Std.Usize) (next : Std.Usize) (sets1 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (worker : rests.Worker)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rests.Worker × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
    ((core.result.Result Unit pingo.Abort) × rests.Worker × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), worker, kept))
  | some «at» =>
    let «from» ← rests.BATCH * «at»
    let i := Slice.len sets1
    let i1 ← «at» + 1#usize
    let i2 ← rests.BATCH * i1
    let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
    let s := alloc.vec.Vec.deref plan.factors
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) sets1 { start := «from», «end» := «to» }
    let (r, worker1) ← rests.Worker.draw worker source seeds s a s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 ← class.Class.polys source.class
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) worker1.batch
      let s2 := alloc.vec.Vec.deref v
      let i4 ← next + «from»
      let i5 ← next + «to»
      let kept1 ← rests.keep i3 s2 kept i4 i5
      ok (cont (iter1, worker1, kept1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, worker1, kept))

/-- [glaze_keygen::rests::kept_level]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.kept_level_loop
  (iter : core.ops.range.Range Std.Usize) (source : draws.Source)
  (seeds : Slice Std.U8) (plan : rests.Plan) (a : Std.Usize)
  (worker : rests.Worker)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (next : Std.Usize) (sets1 : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × rests.Worker × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
  := do
  loop
    (fun (iter1, worker1, kept1) => rests.kept_level_loop.body source seeds
      plan a next sets1 iter1 worker1 kept1)
    (iter, worker, kept)

/-- [glaze_keygen::rests::kept_level]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.kept_level
  (source : draws.Source) (seeds : Slice Std.U8) (plan : rests.Plan)
  (a : Std.Usize) (w : Std.Usize) (worker : rests.Worker)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (next : Std.Usize) :
  Result ((core.result.Result Unit pingo.Abort) × rests.Worker × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
  := do
  let sets1 ← rests.Plan.sets plan a w
  let i := Slice.len sets1
  let i1 ← core.num.Usize.div_ceil i rests.BATCH
  rests.kept_level_loop { start := 0#usize, «end» := i1 } source seeds plan a
    worker kept next sets1

/-- [glaze_keygen::rests::kept_part]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.kept_part_loop.body
  (source : draws.Source) (seeds : Slice Std.U8)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (worker : rests.Worker) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) ×
    rests.Worker × Std.Usize) ((core.result.Result rests.Totals pingo.Abort) ×
    (Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok worker.totals, kept))
  | some a =>
    let (r, worker1, kept1) ←
      rests.kept_level source seeds { levels := v, factors := v1, parts := i }
        a w worker kept next
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ← rests.Plan.sets { levels := v, factors := v1, parts := i } a w
      let i1 := Slice.len s
      let next1 ← next + i1
      ok (cont (iter1, kept1, worker1, next1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          rests.Totals (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, kept1))

/-- [glaze_keygen::rests::kept_part]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.kept_part_loop
  (iter : core.ops.range.Range Std.Usize) (source : draws.Source)
  (seeds : Slice Std.U8) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec Std.U32) (i : Std.Usize) (w : Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (worker : rests.Worker) (next : Std.Usize) :
  Result ((core.result.Result rests.Totals pingo.Abort) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
  := do
  loop
    (fun (iter1, kept1, worker1, next1) => rests.kept_part_loop.body source
      seeds v v1 i w iter1 kept1 worker1 next1)
    (iter, kept, worker, next)

/-- [glaze_keygen::rests::kept_part]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.kept_part
  (source : draws.Source) (seeds : Slice Std.U8) (plan : rests.Plan)
  (w : Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (start : Std.Usize) :
  Result ((core.result.Result rests.Totals pingo.Abort) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
  := do
  let r ← rests.Worker.new source
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len plan.levels
    rests.kept_part_loop { start := 0#usize, «end» := i } source seeds
      plan.levels plan.factors plan.parts w kept val start
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rests.Totals (core.convert.FromSame pingo.Abort) residual
    ok (r1, kept)

/-- [glaze_keygen::rests::keep_all]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.keep_all_loop.body
  (source : draws.Source) (seeds : Slice Std.U8)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (starts : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (items : alloc.vec.Vec Std.Usize) (all : alloc.vec.Vec rests.Totals)
  (refused : Option pingo.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))) ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec rests.Totals) × (Option
    pingo.Abort)) ((Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
    16#usize)))) × (alloc.vec.Vec rests.Totals) × (Option pingo.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, all, refused))
  | some «at» =>
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        items «at»
    let (w, i2) ← core.mem.take core.default.DefaultUsize i1
    let i3 ← Slice.index_usize starts w
    let (r, kept1) ←
      rests.kept_part source seeds { levels := v, factors := v1, parts := i } w
        kept i3
    let (refused1, all1) ← rests.noted r all refused
    let items1 := index_mut_back i2
    ok (cont (iter1, kept1, items1, all1, refused1))

/-- [glaze_keygen::rests::keep_all]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.keep_all_loop
  (iter : core.ops.range.Range Std.Usize) (source : draws.Source)
  (seeds : Slice Std.U8) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec Std.U32) (i : Std.Usize) (starts : Slice Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (items : alloc.vec.Vec Std.Usize) (all : alloc.vec.Vec rests.Totals)
  (refused : Option pingo.Abort) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
    × (alloc.vec.Vec rests.Totals) × (Option pingo.Abort))
  := do
  loop
    (fun (iter1, kept1, items1, all1, refused1) => rests.keep_all_loop.body
      source seeds v v1 i starts iter1 kept1 items1 all1 refused1)
    (iter, kept, items, all, refused)

/-- [glaze_keygen::rests::keep_all]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.keep_all
  {W : Type} (WorkersInst : Workers W) (source : draws.Source)
  (seeds : Slice Std.U8) (plan : rests.Plan) (starts : Slice Std.Usize)
  (kept : Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize))))
  (_workers : W) :
  Result ((core.result.Result (alloc.vec.Vec rests.Totals) pingo.Abort) ×
    (Slice (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16 16#usize)))))
  := do
  let items ← rests.numbers plan.parts
  let i := alloc.vec.Vec.len items
  let (kept1, all, refused) ←
    rests.keep_all_loop { start := 0#usize, «end» := i } source seeds
      plan.levels plan.factors plan.parts starts kept items (alloc.vec.Vec.new
      rests.Totals) none
  match refused with
  | none => ok (core.result.Result.Ok all, kept1)
  | some first => ok (core.result.Result.Err first, kept1)

/-- [glaze_keygen::rests::all]: loop body 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.all_loop0.body
  (sums : alloc.vec.Vec rests.Totals) (iter : core.ops.range.Range Std.Usize)
  (totals : rests.Totals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rests.Totals)
    rests.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some w =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice rests.Totals)
        sums w
    let totals1 ← rests.Totals.add totals t
    ok (cont (iter1, totals1))

/-- [glaze_keygen::rests::all]: loop 0:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.all_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec rests.Totals)
  (totals : rests.Totals) :
  Result rests.Totals
  := do
  loop
    (fun (iter1, totals1) => rests.all_loop0.body sums iter1 totals1)
    (iter, totals)

/-- [glaze_keygen::rests::all]: loop body 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.all_loop1.body
  (starts : alloc.vec.Vec Std.Usize) (tables1 : rests.Tables)
  (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  (Array Std.I16 16#usize)))))
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
  (alloc.vec.Vec (Array Std.I32 16#usize)))))) (refused : Option pingo.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
    16#usize))))) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))))) × (Option
    pingo.Abort)) ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize)))))) × (Option
    pingo.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, refused))
  | some «at» =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I16
        16#usize))))) items «at»
    let (run1, v1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (zeroize.Zeroizing
        (alloc.vec.Vec (Array Std.I16 16#usize)))) v
    let s := alloc.vec.Vec.deref starts
    let r ← rests.Tables.passes tables1 run1 s
    let (refused1, all1) ← rests.noted r all refused
    let items1 := index_mut_back v1
    ok (cont (iter1, items1, all1, refused1))

/-- [glaze_keygen::rests::all]: loop 1:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.all_loop1
  (iter : core.ops.range.Range Std.Usize) (starts : alloc.vec.Vec Std.Usize)
  (tables1 : rests.Tables)
  (items : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  (Array Std.I16 16#usize)))))
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
  (alloc.vec.Vec (Array Std.I32 16#usize)))))) (refused : Option pingo.Abort) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize)))))) × (Option pingo.Abort))
  := do
  loop
    (fun (iter1, items1, all1, refused1) => rests.all_loop1.body starts tables1
      iter1 items1 all1 refused1)
    (iter, items, all, refused)

/-- [glaze_keygen::rests::all]: loop body 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.rests.all_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (made : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
  (alloc.vec.Vec (Array Std.I32 16#usize))))))
  (slices : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  (Array Std.I32 16#usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I32 16#usize)))))) × (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 16#usize)))))) (alloc.vec.Vec (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 16#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slices)
  | some w =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
        Std.I32 16#usize)))))) made w
    let (slices1, v1) ← alloc.vec.Vec.append Global slices v
    let made1 := index_mut_back v1
    ok (cont (iter1, made1, slices1))

/-- [glaze_keygen::rests::all]: loop 2:
    Source: 'glaze/keygen/src/rests.rs' -/
@[rust_loop]
def _root_.glaze_keygen.rests.all_loop2
  (iter : core.ops.range.Range Std.Usize)
  (made : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
  (alloc.vec.Vec (Array Std.I32 16#usize))))))
  (slices : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  (Array Std.I32 16#usize))))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I32 16#usize)))))
  := do
  loop
    (fun (iter1, made1, slices1) => rests.all_loop2.body iter1 made1 slices1)
    (iter, made, slices)

/-- [glaze_keygen::rests::all]:
    Source: 'glaze/keygen/src/rests.rs' -/
def _root_.glaze_keygen.rests.all
  {W : Type} (WorkersInst : Workers W) (source : draws.Source)
  (seeds : Slice Std.U8) (workers : W) :
  Result (core.result.Result rests.All pingo.Abort)
  := do
  let i ← WorkersInst.count workers
  let i1 ← rests.pass_count source.class i
  let plan ← rests.Plan.new source i1
  let polys ← class.Class.polys source.class
  let (starts, count) ← rests.Plan.starts plan
  let i2 ← polys * 256#usize
  let i3 ← i2 / rests.SIDE
  let r ← rests.blocks i3 count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref starts
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
    let (r1, s2) ← rests.keep_all WorkersInst source seeds plan s s1 workers
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← rests.Totals.new source.class
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i4 := alloc.vec.Vec.len val1
        let val3 := deref_mut_back s2
        let totals ←
          rests.all_loop0 { start := 0#usize, «end» := i4 } val1 val2
        let (v, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes))) totals.carried
        let (s3, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
            256#usize)) v { start := polys }
        let s4 ← rests.settle s3
        let s5 := alloc.vec.Vec.deref plan.levels
        let tables1 ← rests.Tables.new source.class s5
        let (s6, _) ← lift (alloc.vec.Vec.deref_mut val3)
        let (runs, _) ← rests.regroup s6 plan.parts
        let i5 := alloc.vec.Vec.len runs
        let v1 := index_mut_back s4
        let z := deref_mut_back1 v1
        let (all, refused) ←
          rests.all_loop1 { start := 0#usize, «end» := i5 } starts tables1 runs
            (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
            (alloc.vec.Vec (Array Std.I32 16#usize)))))) none
        let r3 ←
          match refused with
          | none => ok (core.result.Result.Ok all)
          | some first => ok (core.result.Result.Err first)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let i6 ← polys * 256#usize
          let i7 ← i6 / rests.SIDE
          let slices :=
            alloc.vec.Vec.with_capacity (alloc.vec.Vec (zeroize.Zeroizing
              (alloc.vec.Vec (Array Std.I32 16#usize)))) i7
          let i8 := alloc.vec.Vec.len val4
          let slices1 ←
            rests.all_loop2 { start := 0#usize, «end» := i8 } val4 slices
          ok (core.result.Result.Ok
            { slices := slices1, totals := { totals with carried := z } })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            rests.All (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          rests.All (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rests.All (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rests.All (core.convert.FromSame pingo.Abort) residual

end glaze_keygen
