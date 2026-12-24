-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::shamir::weight]: loop body 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.shamir.weight_loop.body
  (set : Slice Std.Usize) (i : Std.Usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some a =>
    let i1 ← Slice.index_usize set a
    if i1 != i
    then
      let i2 ← lift (UScalar.hcast .I64 x)
      let i3 ← Slice.index_usize set a
      let i4 ← lift (UScalar.hcast .I64 i3)
      let i5 ← i2 - i4
      let i6 ← i5 - 1#i64
      let i7 ← prime.reduce_signed i6
      let above1 ← prime.mul above i7
      let i8 ← lift (UScalar.hcast .I64 i)
      let i9 ← Slice.index_usize set a
      let i10 ← lift (UScalar.hcast .I64 i9)
      let i11 ← i8 - i10
      let i12 ← prime.reduce_signed i11
      let below1 ← prime.mul below i12
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [rime_earned::groups::shamir::weight]: loop 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.shamir.weight_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (i : Std.Usize) (x : Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => groups.shamir.weight_loop.body set i x
      iter1 above1 below1)
    (iter, above, below)

/-- [rime_earned::groups::shamir::weight]:
    Source: 'rime-earned/src/groups/shamir.rs' -/
def _root_.rime_earned.groups.shamir.weight
  (set : Slice Std.Usize) (i : Std.Usize) (x : Std.Usize) :
  Result Std.U32
  := do
  let i1 := Slice.len set
  let (above, below) ←
    groups.shamir.weight_loop { start := 0#usize, «end» := i1 } set i x 1#u32
      1#u32
  let i2 ← prime.inverse below
  prime.mul above i2

/-- [rime_earned::groups::shamir::scaled]: loop body 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.shamir.scaled_loop.body
  (share : Slice (Array Std.U32 256#usize)) (factor : Std.U32) (half : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize share i
    let i2 ← Array.index_usize a i1
    let i3 ← prime.mul i2 factor
    let lifted ← lift (core.num.U32.wrapping_add i3 half)
    let i4 ← lift (core.convert.num.FromU64U32.from lifted)
    let i5 ← prime.reduce i4
    let i6 ← lift (UScalar.hcast .I32 i5)
    let i7 ← lift (UScalar.hcast .I32 half)
    let i8 ← lift (core.num.I32.wrapping_sub i6 i7)
    let i9 ← p / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out i9
    let i10 ← p % 256#usize
    let a2 ← Array.update a1 i10 i8
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::groups::shamir::scaled]: loop 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.shamir.scaled_loop
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.U32 256#usize)) (factor : Std.U32)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (half : Std.U32) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => groups.shamir.scaled_loop.body share factor half
      iter1 out1)
    (iter, out)

/-- [rime_earned::groups::shamir::scaled]:
    Source: 'rime-earned/src/groups/shamir.rs' -/
def _root_.rime_earned.groups.shamir.scaled
  (share : Slice (Array Std.U32 256#usize)) (factor : Std.U32) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#i32
  let i := Slice.len share
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← prime.PRIME
  let i2 ← i1 - 1#u32
  let half ← i2 / 2#u32
  let i3 := Slice.len share
  let i4 ← 256#usize * i3
  groups.shamir.scaled_loop { start := 0#usize, «end» := i4 } share factor out
    half

/-- [rime_earned::groups::shamir::step]: loop body 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.shamir.step_loop.body
  (i : Std.Usize) (next : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (acc : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some p =>
    let i1 ← p / 256#usize
    let i2 ← p % 256#usize
    let a ← Slice.index_usize acc i1
    let i3 ← Array.index_usize a i2
    let i4 ← lift (core.convert.num.FromU64U32.from i3)
    let i5 ← lift (UScalar.cast .U64 i)
    let i6 ← i5 + 1#u64
    let up ← lift (core.num.U64.wrapping_mul i4 i6)
    let i7 ← p / 256#usize
    let i8 ← p % 256#usize
    let a1 ← Slice.index_usize next i7
    let i9 ← Array.index_usize a1 i8
    let i10 ← lift (core.convert.num.FromU64U32.from i9)
    let i11 ← lift (core.num.U64.wrapping_add up i10)
    let i12 ← prime.reduce i11
    let i13 ← p / 256#usize
    let i14 ← p % 256#usize
    let (a2, index_mut_back) ← Slice.index_mut_usize acc i13
    let a3 ← Array.update a2 i14 i12
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::groups::shamir::step]: loop 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.shamir.step_loop
  (iter : core.ops.range.Range Std.Usize)
  (acc : Slice (Array Std.U32 256#usize)) (i : Std.Usize)
  (next : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, acc1) => groups.shamir.step_loop.body i next iter1 acc1)
    (iter, acc)

/-- [rime_earned::groups::shamir::step]:
    Source: 'rime-earned/src/groups/shamir.rs' -/
def _root_.rime_earned.groups.shamir.step
  (acc : Slice (Array Std.U32 256#usize)) (i : Std.Usize)
  (next : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i1 := Slice.len acc
  let i2 ← 256#usize * i1
  groups.shamir.step_loop { start := 0#usize, «end» := i2 } acc i next

/-- [rime_earned::groups::shamir::add_times]: loop body 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.shamir.add_times_loop.body
  (share : Slice (Array Std.U32 256#usize)) (factor : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize share i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.convert.num.FromU64U32.from i2)
    let i4 ← lift (core.convert.num.FromU64U32.from factor)
    let term ← lift (core.num.U64.wrapping_mul i3 i4)
    let i5 ← p / 256#usize
    let i6 ← p % 256#usize
    let a1 ← Slice.index_usize sum i5
    let i7 ← Array.index_usize a1 i6
    let i8 ← lift (core.convert.num.FromU64U32.from i7)
    let i9 ← lift (core.num.U64.wrapping_add term i8)
    let i10 ← prime.reduce i9
    let i11 ← p / 256#usize
    let i12 ← p % 256#usize
    let (a2, index_mut_back) ← Slice.index_mut_usize sum i11
    let a3 ← Array.update a2 i12 i10
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::groups::shamir::add_times]: loop 0:
    Source: 'rime-earned/src/groups/shamir.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.shamir.add_times_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize))
  (share : Slice (Array Std.U32 256#usize)) (factor : Std.U32) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => groups.shamir.add_times_loop.body share factor iter1
      sum1)
    (iter, sum)

/-- [rime_earned::groups::shamir::add_times]:
    Source: 'rime-earned/src/groups/shamir.rs' -/
def _root_.rime_earned.groups.shamir.add_times
  (sum : Slice (Array Std.U32 256#usize))
  (share : Slice (Array Std.U32 256#usize)) (factor : Std.U32) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len sum
  let i1 ← 256#usize * i
  groups.shamir.add_times_loop { start := 0#usize, «end» := i1 } sum share
    factor

end rime_earned
