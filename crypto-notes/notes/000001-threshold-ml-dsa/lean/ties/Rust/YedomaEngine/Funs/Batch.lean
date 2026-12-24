-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.Zeroizing
import Rust.YedomaEngine.Funs.AllocSrcVecMod
import Rust.YedomaEngine.Funs.Deal
import Rust.YedomaEngine.Funs.Layout
import Rust.YedomaEngine.Funs.SeedEngineSrcProgram
import Rust.YedomaEngine.Funs.Sign
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::batch::STACK]
    Source: 'yedoma/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.batch.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [yedoma::batch::{impl core::default::Default for yedoma::batch::Held}::default]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Held.Insts.CoreDefaultDefault.default : Result batch.Held := do
  let z ←
    zeroize.Zeroizing.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))
  let z1 ←
    zeroize.Zeroizing.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec Std.U32))
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
  let z2 ←
    zeroize.Zeroizing.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))
  ok { y := z, summands := z1, own := z2 }

/-- Trait implementation: [yedoma::batch::{impl core::default::Default for yedoma::batch::Held}]
    Source: 'yedoma/src/batch.rs' -/
@[reducible]
def _root_.yedoma.batch.Held.Insts.CoreDefaultDefault : core.default.Default batch.Held := {
  default := batch.Held.Insts.CoreDefaultDefault.default
}

/-- [yedoma::batch::times]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.times_loop.body
  (out : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) («to» : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some l =>
    let i ← l / 256#usize
    let i1 ← l % 256#usize
    let a ← Array.index_usize out i
    let i2 ← Array.index_usize a i1
    let i3 ← mldsa.ring.Q - 16#u32
    let i4 ← mldsa.ring.mul i2 i3
    let to1 ← alloc.vec.Vec.push «to» i4
    ok (cont (iter1, to1))

/-- [yedoma::batch::times]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.times_loop
  (iter : core.ops.range.Range Std.Usize) («to» : alloc.vec.Vec Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, to1) => batch.times_loop.body out iter1 to1)
    (iter, «to»)

/-- [yedoma::batch::times]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.times
  (a : mldsa.ring.Matrix) (kept : Slice Std.U32) (fresh : Slice Std.U32)
  («to» : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let v := Array.repeat 5#usize a1
  let a2 := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a2
  let (a3, index_mut_back) ← Array.index_mut_usize v 0#usize
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) kept { «end» := 256#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  let a4 := to_slice_mut_back s2
  let v1 := index_mut_back a4
  let (a5, index_mut_back1) ← Array.index_mut_usize v1 1#usize
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a5)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) kept { start := 256#usize, «end» := 512#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s3 s4
  let a6 := to_slice_mut_back1 s5
  let v2 := index_mut_back1 a6
  let (a7, index_mut_back2) ← Array.index_mut_usize v2 2#usize
  let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut a7)
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) kept
      { start := 512#usize }
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s6 s7
  let a8 := to_slice_mut_back2 s8
  let v3 := index_mut_back2 a8
  let (a9, index_mut_back3) ← Array.index_mut_usize v3 3#usize
  let (s9, to_slice_mut_back3) ← lift (Array.to_slice_mut a9)
  let s10 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) fresh { «end» := 256#usize }
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s9 s10
  let a10 := to_slice_mut_back3 s11
  let v4 := index_mut_back3 a10
  let (a11, index_mut_back4) ← Array.index_mut_usize v4 4#usize
  let (s12, to_slice_mut_back4) ← lift (Array.to_slice_mut a11)
  let s13 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) fresh
      { start := 256#usize }
  let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s12 s13
  let a12 := to_slice_mut_back4 s14
  let v5 := index_mut_back4 a12
  let s15 ← lift (Array.to_slice v5)
  let (s16, to_slice_mut_back5) ← lift (Array.to_slice_mut out)
  let s17 ← mldsa.ring.Matrix.times a s15 s16
  let out1 := to_slice_mut_back5 s17
  let to1 ←
    batch.times_loop { start := 0#usize, «end» := profile.LOW } «to» out1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v5
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) out1
  ok to1

/-- [yedoma::batch::grow]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.grow_loop.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← m + 1#usize
    let top ← i1 - i
    let i2 ← top - 1#usize
    let i3 ← Slice.index_usize all i2
    let i4 ← Slice.index_usize all top
    let i5 ← lift (UScalar.cast .U32 m)
    let i6 ← seed_engine.fp.mul i4 i5
    let i7 ← seed_engine.fp.sub i3 i6
    let s ← Slice.update all top i7
    ok (cont (iter1, s))

/-- [yedoma::batch::grow]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.grow_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U32) (m : Std.Usize)
  :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, all1) => batch.grow_loop.body m iter1 all1)
    (iter, all)

/-- [yedoma::batch::grow]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.grow
  (all : Slice Std.U32) (m : Std.Usize) : Result (Slice Std.U32) := do
  let i ← m + 1#usize
  let all1 ← batch.grow_loop { start := 0#usize, «end» := i } all m
  let i1 ← Slice.index_usize all1 0#usize
  let i2 ← lift (UScalar.cast .U32 m)
  let i3 ← seed_engine.fp.mul i1 i2
  let i4 ← seed_engine.fp.sub 0#u32 i3
  Slice.update all1 0#usize i4

/-- [yedoma::batch::basis]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.basis_loop0.body
  (all : Slice Std.U32) (size : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U32)
  (carry : Std.U32) (value : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32 × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, value))
  | some i =>
    let i1 ← size - i
    let i2 ← Slice.index_usize all i1
    let i3 ← lift (UScalar.cast .U32 k)
    let i4 ← seed_engine.fp.mul carry i3
    let carry1 ← seed_engine.fp.add i2 i4
    let i5 ← size - 1#usize
    let i6 ← i5 - i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        row i6
    let i7 ← lift (UScalar.cast .U32 k)
    let i8 ← seed_engine.fp.mul value i7
    let value1 ← seed_engine.fp.add carry1 i8
    let row1 := index_mut_back carry1
    ok (cont (iter1, row1, carry1, value1))

/-- [yedoma::batch::basis]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.basis_loop0
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U32)
  (size : Std.Usize) (k : Std.Usize) (row : alloc.vec.Vec Std.U32)
  (carry : Std.U32) (value : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, row1, carry1, value1) => batch.basis_loop0.body all size k
      iter1 row1 carry1 value1)
    (iter, row, carry, value)

/-- [yedoma::batch::basis]: loop body 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.basis_loop1.body
  (scale : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) row i
    let i2 ← seed_engine.fp.mul i1 scale
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        row i
    let row1 := index_mut_back i2
    ok (cont (iter1, row1))

/-- [yedoma::batch::basis]: loop 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.basis_loop1
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U32)
  (scale : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => batch.basis_loop1.body scale iter1 row1)
    (iter, row)

/-- [yedoma::batch::basis]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.basis
  (all : Slice Std.U32) (size : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let row ← alloc.vec.from_elem core.clone.CloneU32 0#u32 size
  let (row1, value) ←
    batch.basis_loop0 { start := 0#usize, «end» := size } all size k row 0#u32
      0#u32
  let scale ← seed_engine.fp.inverse value
  batch.basis_loop1 { start := 0#usize, «end» := size } row1 scale

/-- [yedoma::batch::lagrange]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.lagrange_loop0.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
    let s1 ← batch.grow s m
    let all1 := deref_mut_back s1
    ok (cont (iter1, all1))

/-- [yedoma::batch::lagrange]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.lagrange_loop0
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => batch.lagrange_loop0.body iter1 all1)
    (iter, all)

/-- [yedoma::batch::lagrange]: loop body 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.lagrange_loop1.body
  (size : Std.Usize) (all : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s := alloc.vec.Vec.deref all
    let v ← batch.basis s size k
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [yedoma::batch::lagrange]: loop 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.lagrange_loop1
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (all : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => batch.lagrange_loop1.body size all iter1 out1)
    (iter, out)

/-- [yedoma::batch::lagrange]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.lagrange
  (size : Std.Usize) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) := do
  let i ← size + 1#usize
  let all ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) size
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) all
      0#usize
  let all1 := index_mut_back 1#u32
  let all2 ← batch.lagrange_loop0 { start := 0#usize, «end» := size } all1
  batch.lagrange_loop1 { start := 0#usize, «end» := size } size all2 out

/-- [yedoma::batch::stride]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.stride_loop.body
  («to» : Std.Usize) («from» : Slice Std.U64) (first : Std.Usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i * step
    let lane ← first + i1
    let i2 ← lane / 64#usize
    let i3 ← Slice.index_usize «from» i2
    let i4 ← lane % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← «to» + i
    let i8 ← i7 % 64#usize
    let i9 ← i6 <<< i8
    let i10 ← «to» + i
    let i11 ← i10 / 64#usize
    let i12 ← Slice.index_usize out i11
    let i13 ← lift (i12 ||| i9)
    let s ← Slice.update out i11 i13
    ok (cont (iter1, s))

/-- [yedoma::batch::stride]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.stride_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  («to» : Std.Usize) («from» : Slice Std.U64) (first : Std.Usize)
  (step : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.stride_loop.body «to» «from» first step iter1
      out1)
    (iter, out)

/-- [yedoma::batch::stride]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.stride
  (out : Slice Std.U64) («to» : Std.Usize) («from» : Slice Std.U64)
  (t : (Std.Usize × Std.Usize × Std.Usize)) :
  Result (Slice Std.U64)
  := do
  let (first, step, count1) := t
  batch.stride_loop { start := 0#usize, «end» := count1 } out «to» «from» first
    step

/-- [yedoma::batch::strided]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.strided_loop.body
  («to» : Std.Usize) («from» : Slice Std.U64)
  (lanes : (Std.Usize × Std.Usize × Std.Usize)) (a : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * a
    let i1 ← c + 1#usize
    let i2 ← i1 * a
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
        { start := i, «end» := i2 }
    let i3 ← c * b
    let i4 ← c + 1#usize
    let i5 ← i4 * b
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) «from» { start := i3, «end» := i5 }
    let s2 ← batch.stride s «to» s1 lanes
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [yedoma::batch::strided]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.strided_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  («to» : Std.Usize) («from» : Slice Std.U64)
  (lanes : (Std.Usize × Std.Usize × Std.Usize)) (a : Std.Usize) (b : Std.Usize)
  :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.strided_loop.body «to» «from» lanes a b iter1
      out1)
    (iter, out)

/-- [yedoma::batch::strided]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.strided
  (out : Slice Std.U64) («to» : Std.Usize) («from» : Slice Std.U64)
  (m : Std.Usize) (lanes : (Std.Usize × Std.Usize × Std.Usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  let a ← i / m
  let i1 := Slice.len «from»
  let b ← i1 / m
  batch.strided_loop { start := 0#usize, «end» := m } out «to» «from» lanes a b

/-- [yedoma::batch::merge]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.merge_loop.body
  (known : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (own : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some lane =>
    let i ← Slice.index_usize own lane
    let i1 ← Slice.index_usize known lane
    let i2 ← mldsa.ring.add i i1
    let s ← Slice.update own lane i2
    ok (cont (iter1, s))

/-- [yedoma::batch::merge]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.merge_loop
  (iter : core.ops.range.Range Std.Usize) (own : Slice Std.U32)
  (known : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, own1) => batch.merge_loop.body known iter1 own1)
    (iter, own)

/-- [yedoma::batch::merge]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.merge
  (own : Slice Std.U32) (known : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len own
  batch.merge_loop { start := 0#usize, «end» := i } own known

/-- [yedoma::batch::lined]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.lined_loop.body
  (d : deal.Dealing) (run : seed_engine.run.Run) (lines1 : deal.Lines)
  (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (own : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, own))
  | some w =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) own
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let z ← deal.Dealing.word d run lines1 w true
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← batch.merge s s1
    let z1 ← deal.Dealing.word d run lines1 w false
    let words1 ← alloc.vec.Vec.push words z1
    let v2 := deref_mut_back1 s2
    let own1 := deref_mut_back v2
    ok (cont (iter1, words1, own1))

/-- [yedoma::batch::lined]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.lined_loop
  (iter : core.ops.range.Range Std.Usize) (d : deal.Dealing)
  (run : seed_engine.run.Run) (lines1 : deal.Lines)
  (words : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (own : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, words1, own1) => batch.lined_loop.body d run lines1 iter1
      words1 own1)
    (iter, words, own)

/-- [yedoma::batch::lined]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.lined
  (d : deal.Dealing) (run : seed_engine.run.Run) (lines1 : deal.Lines)
  (leaders : Std.Usize) :
  Result batch.Lined
  := do
  let mixed ← deal.Dealing.mixed d run lines1
  let (count1, lanes) ←
    if leaders > 0#usize
    then
      do
      let i ← leaders + 1#usize
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) mixed
      let i1 := alloc.vec.Vec.len v
      ok (i, i1)
    else ok (0#usize, 0#usize)
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 lanes
  let own ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let (words, own1) ←
    batch.lined_loop { start := 0#usize, «end» := count1 } d run lines1
      (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) own
  ok { mixed, words, own := own1 }

/-- [yedoma::batch::shifts]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.shifts_loop.body
  (run : seed_engine.run.Run) (top : Slice seed_engine.program.Public)
  (lines1 : Slice Std.U32) (constant : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← Slice.index_usize lines1 n
    if i != seed_engine.program.NONE
    then
      let i1 ← constant + mldsa.ring.Q
      let i2 ← Slice.index_usize lines1 n
      let i3 ← lift (UScalar.cast .Usize i2)
      let i4 ←
        layout.number seed_engine.run.Run.Insts.YedomaSignShown run top i3
      let i5 ← i4 <<< 20#i32
      let i6 ← i1 - i5
      let shift ← i6 % mldsa.ring.Q
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out n
      let out1 := index_mut_back shift
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::batch::shifts]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.shifts_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (top : Slice seed_engine.program.Public) (lines1 : Slice Std.U32)
  (constant : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.shifts_loop.body run top lines1 constant iter1
      out1)
    (iter, out)

/-- [yedoma::batch::shifts]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.shifts
  (run : seed_engine.run.Run) (top : Slice seed_engine.program.Public)
  (lines1 : Slice Std.U32) (constant : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len lines1
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len lines1
  batch.shifts_loop { start := 0#usize, «end» := i1 } run top lines1 constant
    out

/-- [yedoma::batch::gather]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.gather_loop.body
  («from» : Slice Std.U32) (lines1 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← Slice.index_usize lines1 n
    if i != seed_engine.program.NONE
    then
      let i1 ← Slice.index_usize lines1 n
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← Slice.index_usize «from» i2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out n
      let out1 := index_mut_back i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::batch::gather]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.gather_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Slice Std.U32)
  (lines1 : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.gather_loop.body «from» lines1 iter1 out1)
    (iter, out)

/-- [yedoma::batch::gather]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.gather
  («from» : Slice Std.U32) (lines1 : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len lines1
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len lines1
  batch.gather_loop { start := 0#usize, «end» := i1 } «from» lines1 out

/-- [yedoma::batch::gather_shifted]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.gather_shifted_loop.body
  («from» : Slice Std.U32) (lines1 : Slice Std.U32) (shifts : Slice Std.U32)
  (times : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← Slice.index_usize lines1 n
    if i != seed_engine.program.NONE
    then
      let i1 ← Slice.index_usize lines1 n
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← Slice.index_usize «from» i2
      let i4 ← Slice.index_usize shifts n
      let i5 ← i4 * times
      let i6 ← mldsa.ring.add i3 i5
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out n
      let out1 := index_mut_back i6
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::batch::gather_shifted]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.gather_shifted_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Slice Std.U32)
  (lines1 : Slice Std.U32) (shifts : Slice Std.U32) (times : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.gather_shifted_loop.body «from» lines1 shifts
      times iter1 out1)
    (iter, out)

/-- [yedoma::batch::gather_shifted]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.gather_shifted
  («from» : Slice Std.U32) (lines1 : Slice Std.U32) (shifts : Slice Std.U32)
  (times : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len lines1
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len lines1
  batch.gather_shifted_loop { start := 0#usize, «end» := i1 } «from» lines1
    shifts times out

/-- [yedoma::batch::residues]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.residues_loop.body
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (lines1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (summands : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done summands)
  | some w =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) summands
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) v w
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v2
    let v3 ← batch.gather s lines1
    let v4 ← alloc.vec.Vec.push v1 v3
    let summands1 := deref_mut_back v4
    ok (cont (iter1, summands1))

/-- [yedoma::batch::residues]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.residues_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (lines1 : Slice Std.U32)
  (summands : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, summands1) => batch.residues_loop.body v lines1 iter1
      summands1)
    (iter, summands)

/-- [yedoma::batch::residues]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.residues
  («from» : batch.Lined) (lines1 : Slice Std.U32) (shifts : Slice Std.U32)
  (leaders : Std.Usize) (outside : Std.U32) :
  Result batch.Held
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) «from».mixed
  let s := alloc.vec.Vec.deref v
  let v1 ← batch.gather_shifted s lines1 shifts 1#u32
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) leaders
  let summands ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v2
  let own ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U32)
  let summands1 ←
    batch.residues_loop { start := 0#usize, «end» := leaders } «from».words
      lines1 summands
  if leaders > 0#usize
  then
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) «from».own
    let s1 := alloc.vec.Vec.deref v3
    let v4 ← batch.gather_shifted s1 lines1 shifts outside
    let own1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v4
    ok { y, summands := summands1, own := own1 }
  else ok { y, summands := summands1, own }

/-- [yedoma::batch::in_lanes]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.in_lanes_loop.body
  (i : Std.Usize) (places : Slice Std.U32) (shape : profile.Shape)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← Slice.index_usize places i1
    let i3 ← i1 % shape.places
    let i4 ← i1 / shape.places
    let i5 ← sort.lane shape i i3 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i5
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [yedoma::batch::in_lanes]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.in_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (places : Slice Std.U32) (shape : profile.Shape)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.in_lanes_loop.body i places shape iter1 out1)
    (iter, out)

/-- [yedoma::batch::in_lanes]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.in_lanes
  (sort1 : layout.Sort) (places : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let shape ← profile.Kind.shape sort1.kind
  let i := Slice.len places
  let out ← alloc.vec.from_elem core.clone.CloneU32 seed_engine.program.NONE i
  let i1 := Slice.len places
  batch.in_lanes_loop { start := 0#usize, «end» := i1 } sort1.count places
    shape out

/-- [yedoma::batch::subtract]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.subtract_loop.body
  (p : profile.Profile) (count1 : Std.Usize) (k : Std.Usize)
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (form : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some n =>
    let lane ← layout.rounded p count1 k n
    let i ← Slice.index_usize x n
    let i1 ← mldsa.ring.Q / 2#u32
    let i2 ← mldsa.ring.add i i1
    let i3 ← Slice.index_usize form lane
    let i4 ← mldsa.ring.sub i2 i3
    let s ← Slice.update form lane i4
    ok (cont (iter1, s))

/-- [yedoma::batch::subtract]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.subtract_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (count1 : Std.Usize) (k : Std.Usize) (x : Slice Std.U32)
  (form : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, form1) => batch.subtract_loop.body p count1 k x iter1 form1)
    (iter, form)

/-- [yedoma::batch::subtract]:
    Source: 'yedoma/src/batch.rs' -/
@[reducible]
def _root_.yedoma.batch.subtract
  (p : profile.Profile) (count1 : Std.Usize) (k : Std.Usize)
  (x : Slice Std.U32) (form : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  batch.subtract_loop { start := 0#usize, «end» := profile.LOW } p count1 k x
    form

/-- [yedoma::batch::last_words]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.last_words_loop.body
  (code : profile.Code) (rest : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (own : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some l =>
    let i ← Slice.index_usize own l
    let i1 ← mldsa.ring.add i rest
    let i2 ← lines.last_word code i1
    let s ← Slice.update own l i2
    ok (cont (iter1, s))

/-- [yedoma::batch::last_words]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.last_words_loop
  (iter : core.ops.range.Range Std.Usize) (code : profile.Code)
  (own : Slice Std.U32) (rest : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, own1) => batch.last_words_loop.body code rest iter1 own1)
    (iter, own)

/-- [yedoma::batch::last_words]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.last_words
  (code : profile.Code) (own : Slice Std.U32) : Result (Slice Std.U32) := do
  let i ← mldsa.ring.Q / 2#u32
  let i1 ← lines.rounding_constant code
  let rest ← mldsa.ring.sub i i1
  let i2 := Slice.len own
  batch.last_words_loop { start := 0#usize, «end» := i2 } code own rest

/-- [yedoma::batch::less]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.less_loop.body
  (constant : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (shift : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shift)
  | some l =>
    let i ← Slice.index_usize shift l
    let i1 ← mldsa.ring.sub i constant
    let s ← Slice.update shift l i1
    ok (cont (iter1, s))

/-- [yedoma::batch::less]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.less_loop
  (iter : core.ops.range.Range Std.Usize) (shift : Slice Std.U32)
  (constant : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, shift1) => batch.less_loop.body constant iter1 shift1)
    (iter, shift)

/-- [yedoma::batch::less]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.less
  (shift : Slice Std.U32) (constant : Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len shift
  batch.less_loop { start := 0#usize, «end» := i } shift constant

/-- [yedoma::batch::have]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.have_loop.body
  (list : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some lane =>
    let i ← Slice.index_usize list lane
    let i1 ← lift (UScalar.cast_fromBool .U64 (i != seed_engine.program.NONE))
    let i2 ← lane % 64#usize
    let i3 ← i1 <<< i2
    let i4 ← lane / 64#usize
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i4
    let i6 ← lift (i5 ||| i3)
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [yedoma::batch::have]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.have_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.have_loop.body list iter1 out1)
    (iter, out)

/-- [yedoma::batch::have]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.have (list : Slice Std.U32) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len list
  let i1 ← core.num.Usize.div_ceil i 64#usize
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := Slice.len list
  batch.have_loop { start := 0#usize, «end» := i2 } list out

/-- [yedoma::batch::add_times]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.add_times_loop.body
  (points : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some l =>
    let i ← Slice.index_usize row l
    let i1 ← Slice.index_usize points l
    let i2 ← lift (core.num.U32.wrapping_mul i1 weight)
    let i3 ← lift (core.num.U32.wrapping_add i i2)
    let s ← Slice.update row l i3
    ok (cont (iter1, s))

/-- [yedoma::batch::add_times]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.add_times_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (points : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => batch.add_times_loop.body points weight iter1 row1)
    (iter, row)

/-- [yedoma::batch::add_times]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.add_times
  (row : Slice Std.U32) (points : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len row
  batch.add_times_loop { start := 0#usize, «end» := i } row points weight

/-- [yedoma::batch::evaluate]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.evaluate_loop0.body
  (weights : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some l =>
    let i ← Slice.index_usize weights 0#usize
    let s ← Slice.update row l i
    ok (cont (iter1, s))

/-- [yedoma::batch::evaluate]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.evaluate_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U32)
  (row : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => batch.evaluate_loop0.body weights iter1 row1)
    (iter, row)

/-- [yedoma::batch::evaluate]: loop body 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.evaluate_loop1.body
  (run : seed_engine.run.Run) (powers : Slice seed_engine.program.Wire)
  (weights : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let w ← Slice.index_usize powers i
    let s ← seed_engine.run.Run.residues run w
    let i1 ← i + 1#usize
    let i2 ← Slice.index_usize weights i1
    let row1 ← batch.add_times row s i2
    ok (cont (iter1, row1))

/-- [yedoma::batch::evaluate]: loop 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.evaluate_loop1
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (powers : Slice seed_engine.program.Wire) (weights : Slice Std.U32)
  (row : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => batch.evaluate_loop1.body run powers weights iter1
      row1)
    (iter, row)

/-- [yedoma::batch::evaluate]: loop body 2:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.evaluate_loop2.body
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some l =>
    let i ← Slice.index_usize row l
    let i1 ← seed_engine.fp.reduce i
    let s ← Slice.update row l i1
    ok (cont (iter1, s))

/-- [yedoma::batch::evaluate]: loop 2:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.evaluate_loop2
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => batch.evaluate_loop2.body iter1 row1)
    (iter, row)

/-- [yedoma::batch::evaluate]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.evaluate
  (run : seed_engine.run.Run) (powers : Slice seed_engine.program.Wire)
  (weights : Slice Std.U32) (row : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len row
  let row1 ← batch.evaluate_loop0 { start := 0#usize, «end» := i } weights row
  let i1 := Slice.len powers
  let row2 ←
    batch.evaluate_loop1 { start := 0#usize, «end» := i1 } run powers weights
      row1
  let i2 := Slice.len row2
  batch.evaluate_loop2 { start := 0#usize, «end» := i2 } row2

/-- [yedoma::batch::lanes_of]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.lanes_of
  (run : seed_engine.run.Run) (powers : Slice seed_engine.program.Wire) :
  Result Std.Usize
  := do
  let b ← core.slice.Slice.is_empty powers
  if b
  then ok 0#usize
  else
    let p ← seed_engine.run.Run.impl.plan run
    let w ← Slice.index_usize powers 0#usize
    seed_engine.program.Plan.count p w

/-- [yedoma::batch::entries]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.entries_loop.body
  (table : Slice Std.U32) (theta : Std.Usize) (lane : Std.Usize)
  (count1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← lift (k ^^^ theta)
    let i1 ← i * count1
    let i2 ← i1 + lane
    let i3 ← Slice.index_usize table i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [yedoma::batch::entries]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.entries_loop
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U32)
  (theta : Std.Usize) (lane : Std.Usize) (count1 : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.entries_loop.body table theta lane count1 iter1
      out1)
    (iter, out)

/-- [yedoma::batch::entries]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.entries
  (table : Slice Std.U32) (theta : Std.Usize) (p : (Std.Usize × Std.Usize))
  (size : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (lane, count1) := p
  batch.entries_loop { start := 0#usize, «end» := size } table theta lane
    count1 out

/-- [yedoma::batch::table]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.table_loop.body
  (run : seed_engine.run.Run) (all : Slice seed_engine.program.Wire)
  (m : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i3 ← h * i2
    let w ← Slice.index_usize all h
    let s1 ← seed_engine.run.Run.bits run w
    let s2 ← batch.strided s i3 s1 m (i, i1, i2)
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [yedoma::batch::table]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.table_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (all : Slice seed_engine.program.Wire) (m : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.table_loop.body run all m i i1 i2 iter1 out1)
    (iter, out)

/-- [yedoma::batch::table]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.table
  (run : seed_engine.run.Run) (all : Slice seed_engine.program.Wire)
  (m : Std.Usize) (lanes : (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (i, i1, i2) := lanes
  let i3 := Slice.len all
  let i4 ← i2 * i3
  let i5 ← core.num.Usize.div_ceil i4 64#usize
  let i6 ← m * i5
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
  let i7 := Slice.len all
  batch.table_loop { start := 0#usize, «end» := i7 } run all m i i1 i2 out

/-- [yedoma::batch::top_in]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.top_in_loop.body
  (run : seed_engine.run.Run) (r : layout.Rounding) (m : Std.Usize)
  (s : Std.Usize) (a : Std.Usize) (len : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some i =>
    let i1 ← i / m
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.program.Wire)) r.tops i1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v s
    let «from» ← seed_engine.run.Run.bits run w
    let c ← i % m
    let i2 := Slice.len «from»
    let each ← i2 / m
    let i3 ← c * each
    let i4 ← c + 1#usize
    let i5 ← i4 * each
    let plane ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) «from» { start := i3, «end» := i5 }
    let i6 ← c * words
    let i7 ← c + 1#usize
    let i8 ← i7 * words
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) planes { start := i6, «end» := i8 }
    let i9 ← i / m
    let i10 ← i9 * len
    let i11 ← a * len
    let s2 ← seed_engine.wire.copy_bits s1 i10 plane i11 len
    let planes1 := index_mut_back s2
    ok (cont (iter1, planes1))

/-- [yedoma::batch::top_in]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.top_in_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (r : layout.Rounding) (m : Std.Usize) (s : Std.Usize) (a : Std.Usize)
  (len : Std.Usize) (words : Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, planes1) => batch.top_in_loop.body run r m s a len words iter1
      planes1)
    (iter, planes)

/-- [yedoma::batch::top_in]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.top_in
  (run : seed_engine.run.Run) (r : layout.Rounding) (m : Std.Usize)
  (s : Std.Usize) (a : Std.Usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← 4#usize * len
  let words ← core.num.Usize.div_ceil i 64#usize
  let i1 ← m * words
  let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← 4#usize * m
  batch.top_in_loop { start := 0#usize, «end» := i2 } run r m s a len words
    planes

/-- [yedoma::batch::terms]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.terms_loop.body
  (mu : Slice Std.U32) (own : Slice Std.U32) (weight : Std.U32)
  (leads : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Slice.index_usize mu l
    let i1 ← mldsa.ring.mul i weight
    let i2 ← Slice.index_usize own l
    let i3 ← lift (i2 &&& leads)
    let i4 ← mldsa.ring.add i1 i3
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [yedoma::batch::terms]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.terms_loop
  (iter : core.ops.range.Range Std.Usize) (mu : Slice Std.U32)
  (own : Slice Std.U32) (weight : Std.U32) (leads : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.terms_loop.body mu own weight leads iter1 out1)
    (iter, out)

/-- [yedoma::batch::terms]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.terms
  (mu : Slice Std.U32) (own : Slice Std.U32) (weight : Std.U32)
  (leads : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len mu
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len mu
  batch.terms_loop { start := 0#usize, «end» := i1 } mu own weight leads out

/-- [yedoma::batch::sum]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.sum_loop.body
  (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out l
    let i1 ← Slice.index_usize b l
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out l
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [yedoma::batch::sum]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.sum_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.sum_loop.body b iter1 out1)
    (iter, out)

/-- [yedoma::batch::sum]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.sum
  (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 a
  let i := alloc.vec.Vec.len out
  batch.sum_loop { start := 0#usize, «end» := i } b out

/-- [yedoma::batch::add_scaled]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.add_scaled_loop.body
  (values : Slice Std.U32) (phi : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some l =>
    let i ← Slice.index_usize points l
    let i1 ← Slice.index_usize values l
    let i2 ← mldsa.ring.mul i1 phi
    let i3 ← mldsa.ring.add i i2
    let s ← Slice.update points l i3
    ok (cont (iter1, s))

/-- [yedoma::batch::add_scaled]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (values : Slice Std.U32) (phi : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, points1) => batch.add_scaled_loop.body values phi iter1
      points1)
    (iter, points)

/-- [yedoma::batch::add_scaled]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.add_scaled
  (points : Slice Std.U32) (values : Slice Std.U32) (phi : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len points
  batch.add_scaled_loop { start := 0#usize, «end» := i } points values phi

/-- [yedoma::batch::{yedoma::batch::Carried}::new]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Carried.new (count1 : Std.Usize) : Result batch.Carried := do
  let v := alloc.vec.Vec.with_capacity (items.Origin × items.New) count1
  let v1 := alloc.vec.Vec.with_capacity batch.Held count1
  ok { known := v, kinds := (alloc.vec.Vec.new profile.Kind), held := v1 }

/-- [yedoma::batch::{yedoma::batch::Carried}::push]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Carried.push
  (self : batch.Carried) (part : items.Part) : Result batch.Carried := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 part.y
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 part.own
  let own ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ← alloc.vec.Vec.push self.known (part.origin, part.new)
  let v3 ← alloc.vec.Vec.push self.kinds part.kind
  let v4 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU32)
      part.summands
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v4
  let v5 ←
    alloc.vec.Vec.push self.held ({ y, summands := z, own } : batch.Held)
  ok { known := v2, kinds := v3, held := v5 }

/-- [yedoma::batch::fits]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.fits_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (places : Std.Usize) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some d =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v d
    let i := alloc.vec.Vec.len v1
    ok (cont (iter1, good && (i = places)))

/-- [yedoma::batch::fits]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.fits_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (places : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => batch.fits_loop.body z places iter1 good1)
    (iter, good)

/-- [yedoma::batch::fits]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.fits
  (part : batch.Held) (kind : profile.Kind) (leaders : Std.Usize) :
  Result Bool
  := do
  let s ← profile.Kind.shape kind
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) part.y
  let i := alloc.vec.Vec.len v
  let good : Bool ←
    if i = s.places
    then
      do
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) part.summands
      let i1 := alloc.vec.Vec.len v1
      ok (i1 = leaders)
    else ok false
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
      part.summands
  let i1 := alloc.vec.Vec.len v1
  let good1 ←
    batch.fits_loop { start := 0#usize, «end» := i1 } part.summands s.places
      good
  let own ← if leaders > 0#usize
            then ok s.places
            else ok 0#usize
  if good1
  then
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) part.own
    let i2 := alloc.vec.Vec.len v2
    ok (i2 = own)
  else ok false

/-- [yedoma::batch::{yedoma::batch::Carried}::serve]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Carried.serve_loop.body
  (v : alloc.vec.Vec profile.Kind) (v1 : alloc.vec.Vec batch.Held)
  (leaders : Std.Usize) (named : alloc.vec.Vec (items.Name × profile.Kind))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 := alloc.vec.Vec.len v1
    let (iter2, b) ←
      if i < i1
      then
        do
        let k ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            profile.Kind) v i
        let (_, k1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (items.Name × profile.Kind)) named i
        let b1 ← profile.Kind.Insts.CoreCmpPartialEqKind.eq k k1
        let b2 : Bool ←
          if b1
          then
            do
            let h ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                batch.Held) v1 i
            let (_, k2) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (items.Name × profile.Kind)) named i
            batch.fits h k2 leaders
          else ok false
        ok (iter1, b2)
      else ok (iter1, false)
    ok (cont (iter2, good && b))

/-- [yedoma::batch::{yedoma::batch::Carried}::serve]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Carried.serve_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec profile.Kind)
  (v1 : alloc.vec.Vec batch.Held) (leaders : Std.Usize)
  (named : alloc.vec.Vec (items.Name × profile.Kind)) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => batch.Carried.serve_loop.body v v1 leaders named
      iter1 good1)
    (iter, good)

/-- [yedoma::batch::{yedoma::batch::Carried}::serve]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Carried.serve
  (self : batch.Carried) (order : items.Order) (leaders : Std.Usize) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let named ← items.Order.carried order
  let i := alloc.vec.Vec.len named
  let i1 := alloc.vec.Vec.len self.held
  let i2 := alloc.vec.Vec.len named
  let good ←
    batch.Carried.serve_loop { start := 0#usize, «end» := i2 } self.kinds
      self.held leaders named (i <= i1)
  if good
  then
    let i3 := alloc.vec.Vec.len named
    let i4 := alloc.vec.Vec.len self.held
    if i3 != i4
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err seed_engine.Abort.Used)

/-- [yedoma::batch::{yedoma::batch::Carried}::news]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Carried.news_loop.body
  (v : alloc.vec.Vec (items.Origin × items.New))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec items.New) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.New)) (alloc.vec.Vec items.New))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, n) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (items.Origin
        × items.New)) v i
    let out1 ← alloc.vec.Vec.push out n
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Carried}::news]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Carried.news_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (items.Origin × items.New))
  (out : alloc.vec.Vec items.New) :
  Result (alloc.vec.Vec items.New)
  := do
  loop
    (fun (iter1, out1) => batch.Carried.news_loop.body v iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Carried}::news]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Carried.news
  (self : batch.Carried) : Result (alloc.vec.Vec items.New) := do
  let i := alloc.vec.Vec.len self.known
  let out := alloc.vec.Vec.with_capacity items.New i
  let i1 := alloc.vec.Vec.len self.known
  batch.Carried.news_loop { start := 0#usize, «end» := i1 } self.known out

/-- [yedoma::batch::named]: loop body 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.named_loop0_loop0.body
  (v : alloc.vec.Vec (Array items.Named 2#usize)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (used : Std.Usize)
  (both : Array (Std.Usize × Std.Usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Array
    (Std.Usize × Std.Usize) 2#usize)) (Std.Usize × (Array (Std.Usize ×
    Std.Usize) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (used, both))
  | some part =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v a
    let here ← Array.index_usize a1 part
    match here with
    | items.Named.New i =>
      let a2 ← Array.update both part (part, i)
      ok (cont (iter1, used, a2))
    | items.Named.Carried _ =>
      let a2 ← Array.update both part (2#usize, used)
      let used1 ← used + 1#usize
      ok (cont (iter1, used1, a2))

/-- [yedoma::batch::named]: loop 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.named_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize)) (used : Std.Usize)
  (a : Std.Usize) (both : Array (Std.Usize × Std.Usize) 2#usize) :
  Result (Std.Usize × (Array (Std.Usize × Std.Usize) 2#usize))
  := do
  loop
    (fun (iter1, used1, both1) => batch.named_loop0_loop0.body v a iter1 used1
      both1)
    (iter, used, both)

/-- [yedoma::batch::named]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.named_loop0.body
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (used : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Std.Usize × Std.Usize) 2#usize)) × Std.Usize) (alloc.vec.Vec (Array
    (Std.Usize × Std.Usize) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let both := Array.repeat 2#usize (0#usize, 0#usize)
    let (used1, both1) ←
      batch.named_loop0_loop0 { start := 0#usize, «end» := 2#usize } v used a
        both
    let out1 ← alloc.vec.Vec.push out both1
    ok (cont (iter1, out1, used1))

/-- [yedoma::batch::named]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.named_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (out : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (used : Std.Usize) :
  Result (alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  := do
  loop
    (fun (iter1, out1, used1) => batch.named_loop0.body v iter1 out1 used1)
    (iter, out, used)

/-- [yedoma::batch::named]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.named
  (order : items.Order) :
  Result (alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  := do
  let i := alloc.vec.Vec.len order.attempts
  let out :=
    alloc.vec.Vec.with_capacity (Array (Std.Usize × Std.Usize) 2#usize) i
  let i1 := alloc.vec.Vec.len order.attempts
  batch.named_loop0 { start := 0#usize, «end» := i1 } order.attempts out
    0#usize

/-- [yedoma::batch::empty]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.empty_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec batch.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    batch.Held)) (alloc.vec.Vec batch.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let h ← batch.Held.Insts.CoreDefaultDefault.default
    let out1 ← alloc.vec.Vec.push out h
    ok (cont (iter1, out1))

/-- [yedoma::batch::empty]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.empty_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec batch.Held) :
  Result (alloc.vec.Vec batch.Held)
  := do
  loop
    (fun (iter1, out1) => batch.empty_loop.body iter1 out1)
    (iter, out)

/-- [yedoma::batch::empty]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.empty (count1 : Std.Usize) : Result (alloc.vec.Vec batch.Held) := do
  let out := alloc.vec.Vec.with_capacity batch.Held count1
  batch.empty_loop { start := 0#usize, «end» := count1 } out

/-- [yedoma::batch::{yedoma::batch::Batch}::begin]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.begin
  (group : key.Group) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (request : seed_engine.name.Request)
  (order : items.Order) (carried : batch.Carried) (rules : Std.U64) :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let b ← profile.Profile.valid group.profile
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 request.kid
        group.kid
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if request.outsiders != 0#u32
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let c ← profile.Profile.code group.profile
        let i ← profile.Code.leaders c
        let r ← batch.Carried.serve carried order i
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v ← batch.Carried.news carried
          let s := alloc.vec.Vec.deref v
          let r1 ←
            layout.Layout.new group.profile keys.terms request.preparers order
              s rules
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (layout1, plan) := val
            let s1 := alloc.vec.Vec.deref carried.known
            let v1 ← items.Order.held order s1
            let s2 := alloc.vec.Vec.deref v1
            let r2 ← seed_engine.run.Run.start keys salt request s2 plan
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (run, out) := val1
              let i1 := alloc.vec.Vec.len order.kept
              let v2 ← batch.empty i1
              let i2 := alloc.vec.Vec.len order.fresh
              let v3 ← batch.empty i2
              let named ← batch.named order
              let z ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                  (alloc.vec.Vec.new Std.U32)
              ok (core.result.Result.Ok
                ({
                   run,
                   layout := layout1,
                   me := keys.me,
                   held := (Array.make 3#usize [ v2, v3, carried.held ]),
                   named,
                   gates := z
                 }, out))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::batch::{yedoma::batch::Batch}::start]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.start_loop.body
  (parts : Slice (pool.Held items.Part)) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (carried : batch.Carried) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Carried)
    batch.Carried)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carried)
  | some i =>
    let i1 ← Slice.index_usize places i
    let h ← Slice.index_usize parts i1
    let carried1 ← batch.Carried.push carried h.item
    ok (cont (iter1, carried1))

/-- [yedoma::batch::{yedoma::batch::Batch}::start]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.start_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (pool.Held items.Part)) (places : Slice Std.Usize)
  (carried : batch.Carried) :
  Result batch.Carried
  := do
  loop
    (fun (iter1, carried1) => batch.Batch.start_loop.body parts places iter1
      carried1)
    (iter, carried)

/-- [yedoma::batch::{yedoma::batch::Batch}::start]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.start
  (group : key.Group) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (request : seed_engine.name.Request)
  (order : items.Order) (parts : Slice (pool.Held items.Part))
  (places : Slice Std.Usize) :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let i := Slice.len places
  let carried ← batch.Carried.new i
  let i1 := Slice.len places
  let carried1 ←
    batch.Batch.start_loop { start := 0#usize, «end» := i1 } parts places
      carried
  batch.Batch.begin group keys salt request order carried1 0#u64

/-- [yedoma::batch::{yedoma::batch::Batch}::room]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.room
  (self : batch.Batch) (i : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i1 ← i / 3#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec seed_engine.program.Wire) 3#usize)) self.layout.powers i1
  let i2 ← i % 3#usize
  let v ← Array.index_usize a i2
  let s := alloc.vec.Vec.deref v
  let i3 ← batch.lanes_of self.run s
  alloc.vec.from_elem core.clone.CloneU32 0#u32 i3

/-- [yedoma::batch::{yedoma::batch::Batch}::digit_lines]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.digit_lines
  (self : batch.Batch) (i : Std.Usize) :
  Result ((alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let picked ←
    layout.Slot.picked seed_engine.run.Run.Insts.YedomaSignShown l
      self.layout.profile self.layout.order self.run
  let z ← deal.Dealing.mixed self.layout.dealing self.run l.digits
  ok (picked, z)

/-- [yedoma::batch::{yedoma::batch::Batch}::lift]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.lift (self : batch.Batch) : Result Std.U32 := do
  let c ← profile.Profile.code self.layout.profile
  let i ← lines.short_constant c
  let i1 ← 2#u32 * seed_engine.fp.MOD
  i + i1

/-- [yedoma::batch::{yedoma::batch::Batch}::sort]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.sort
  (self : batch.Batch) (i : Std.Usize) (g : Std.Usize) :
  Result layout.Sort
  := do
  let (_, s) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort)
    s.sorts g

/-- [yedoma::batch::{yedoma::batch::Batch}::digit]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.digit
  (self : batch.Batch) (t : (Std.Usize × Std.Usize × Std.Usize))
  (lane : Std.Usize) (line : Std.Usize) :
  Result (Std.Usize × Std.Usize × Std.U32)
  := do
  let (i, g, side) := t
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let sort1 ← batch.Batch.sort self i g
  let digits ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
      sort1.digits side
  let s := alloc.vec.Vec.deref l.digit_top
  let i1 ←
    layout.number seed_engine.run.Run.Insts.YedomaSignShown self.run s line
  let top ← i1 <<< 6#i32
  let s1 := alloc.vec.Vec.deref digits.rest
  let i2 ←
    layout.number seed_engine.run.Run.Insts.YedomaSignShown self.run s1 lane
  let i3 ← i2 <<< digits.bits
  let opened ← lift (top ||| i3)
  let r ←
    layout.Sort.short_slot sort1 self.layout.profile self.layout.order lane
  let i4 ← 3#usize * r
  let i5 ← i4 + digits.bits
  let i6 ← i5 - 4#usize
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      digits.at lane
  ok (i6, i7, opened)

/-- [yedoma::batch::{yedoma::batch::Batch}::digits_of]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.digits_of_loop.body
  (self : batch.Batch) (of : (Std.Usize × Std.Usize × Std.Usize))
  (list : Slice Std.U32) (mixed : Slice Std.U32) (constant : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U32))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U32))) (Slice (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some lane =>
    let i ← Slice.index_usize list lane
    if i != seed_engine.program.NONE
    then
      let i1 ← Slice.index_usize list lane
      let i2 ← lift (UScalar.cast .Usize i1)
      let («at», place, opened) ← batch.Batch.digit self of lane i2
      let i3 ← Slice.index_usize list lane
      let i4 ← lift (UScalar.cast .Usize i3)
      let i5 ← Slice.index_usize mixed i4
      let i6 ← constant - opened
      let i7 ← i6 % seed_engine.fp.MOD
      let i8 ← seed_engine.fp.add i5 i7
      let (v, index_mut_back) ← Slice.index_mut_usize all «at»
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          v place
      let v1 := index_mut_back1 i8
      let s := index_mut_back v1
      ok (cont (iter1, s))
    else ok (cont (iter1, all))

/-- [yedoma::batch::{yedoma::batch::Batch}::digits_of]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.digits_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (of : (Std.Usize × Std.Usize × Std.Usize)) (list : Slice Std.U32)
  (mixed : Slice Std.U32) (all : Slice (alloc.vec.Vec Std.U32))
  (constant : Std.U32) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all1) => batch.Batch.digits_of_loop.body self of list mixed
      constant iter1 all1)
    (iter, all)

/-- [yedoma::batch::{yedoma::batch::Batch}::digits_of]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.digits_of
  (self : batch.Batch) (of : (Std.Usize × Std.Usize × Std.Usize))
  (list : Slice Std.U32) (mixed : Slice Std.U32)
  (all : Slice (alloc.vec.Vec Std.U32)) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  let constant ← batch.Batch.lift self
  let i := Slice.len list
  batch.Batch.digits_of_loop { start := 0#usize, «end» := i } self of list
    mixed all constant

/-- [yedoma::batch::{yedoma::batch::Batch}::digits_in]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.digits_in_loop.body
  (self : batch.Batch) (i : Std.Usize)
  (picked : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize))
  (mixed : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U32))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U32))) (Slice (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some g =>
    let i1 ← g / 2#usize
    let i2 ← g % 2#usize
    let i3 ← g / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec Std.U32) 2#usize)) picked i3
    let i4 ← g % 2#usize
    let v ← Array.index_usize a i4
    let s := alloc.vec.Vec.deref v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) mixed
    let s1 := alloc.vec.Vec.deref v1
    let all1 ← batch.Batch.digits_of self (i, i1, i2) s s1 all
    ok (cont (iter1, all1))

/-- [yedoma::batch::{yedoma::batch::Batch}::digits_in]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.digits_in_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (i : Std.Usize)
  (all : Slice (alloc.vec.Vec Std.U32))
  (picked : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize))
  (mixed : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all1) => batch.Batch.digits_in_loop.body self i picked mixed
      iter1 all1)
    (iter, all)

/-- [yedoma::batch::{yedoma::batch::Batch}::digits_in]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.digits_in
  (self : batch.Batch) (i : Std.Usize) (all : Slice (alloc.vec.Vec Std.U32)) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  let (picked, mixed) ← batch.Batch.digit_lines self i
  let i1 := alloc.vec.Vec.len picked
  let i2 ← 2#usize * i1
  batch.Batch.digits_in_loop { start := 0#usize, «end» := i2 } self i all
    picked mixed

/-- [yedoma::batch::{yedoma::batch::Batch}::slots]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.slots (self : batch.Batch) : Result Std.Usize := do
  ok self.layout.profile.slots

/-- [yedoma::batch::{yedoma::batch::Batch}::all_digits]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.all_digits_loop0.body
  (self : batch.Batch) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let v ← batch.Batch.room self i
    let all1 ← alloc.vec.Vec.push all v
    ok (cont (iter1, all1))

/-- [yedoma::batch::{yedoma::batch::Batch}::all_digits]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.all_digits_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all1) => batch.Batch.all_digits_loop0.body self iter1 all1)
    (iter, all)

/-- [yedoma::batch::{yedoma::batch::Batch}::all_digits]: loop body 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.all_digits_loop1.body
  (r : seed_engine.run.Run) (p : profile.Profile) (o : items.Order)
  (d : deal.Dealing) (v : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v2 : alloc.vec.Vec layout.GateRun)
  (v3 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) (i : Std.Usize)
  (a1 : Array (alloc.vec.Vec batch.Held) 3#usize)
  (v4 : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done all)
  | some i1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
    let s1 ←
      batch.Batch.digits_in
        {
          run := r,
          layout :=
            {
              profile := p,
              order := o,
              dealing := d,
              slots := v,
              powers := v1,
              gates := v2,
              lists := v3,
              rounds := a
            },
          me := i,
          held := a1,
          named := v4,
          gates := z
        } i1 s
    let all1 := deref_mut_back s1
    ok (cont (iter1, all1))

/-- [yedoma::batch::{yedoma::batch::Batch}::all_digits]: loop 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.all_digits_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (p : profile.Profile) (o : items.Order) (d : deal.Dealing)
  (v : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v2 : alloc.vec.Vec layout.GateRun)
  (v3 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) (i : Std.Usize)
  (a1 : Array (alloc.vec.Vec batch.Held) 3#usize)
  (v4 : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all1) => batch.Batch.all_digits_loop1.body r p o d v v1 v2 v3
      a i a1 v4 z iter1 all1)
    (iter, all)

/-- [yedoma::batch::{yedoma::batch::Batch}::all_digits]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.all_digits
  (self : batch.Batch) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) := do
  let i ← batch.Batch.slots self
  let i1 ← 3#usize * i
  let all ←
    batch.Batch.all_digits_loop0 { start := 0#usize, «end» := i1 } self
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  let i2 := alloc.vec.Vec.len self.layout.slots
  batch.Batch.all_digits_loop1 { start := 0#usize, «end» := i2 } self.run
    self.layout.profile self.layout.order self.layout.dealing self.layout.slots
    self.layout.powers self.layout.gates self.layout.lists self.layout.rounds
    self.me self.held self.named self.gates all

/-- [yedoma::batch::{yedoma::batch::Batch}::digits]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.digits_loop.body
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (self : batch.Batch) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × batch.Batch)
    batch.Batch)
  := do
  let (o, all1) ← alloc.vec.Vec.pop Global all
  match o with
  | none => ok (done self)
  | some points =>
    let b ← alloc.vec.Vec.is_empty Global points
    if b
    then ok (cont (all1, self))
    else
      let i := alloc.vec.Vec.len all1
      let i1 ← i / 3#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (alloc.vec.Vec seed_engine.program.Wire) 3#usize)) self.layout.powers
          i1
      let i2 := alloc.vec.Vec.len all1
      let i3 ← i2 % 3#usize
      let v ← Array.index_usize a i3
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Wire) v 0#usize
      let r ← seed_engine.run.Run.give_residues self.run w points
      ok (cont (all1, { self with run := r }))

/-- [yedoma::batch::{yedoma::batch::Batch}::digits]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.digits_loop
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (self : batch.Batch) :
  Result batch.Batch
  := do
  loop
    (fun (all1, self1) => batch.Batch.digits_loop.body all1 self1)
    (all, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::digits]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.digits (self : batch.Batch) : Result batch.Batch := do
  let all ← batch.Batch.all_digits self
  batch.Batch.digits_loop all self

/-- [yedoma::batch::{yedoma::batch::Batch}::picks_in]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.picks_in_loop.body
  (v : alloc.vec.Vec layout.Sort) (iter : core.ops.range.Range Std.Usize)
  (r : seed_engine.run.Run)
  (picked : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)))
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some g =>
    let i ← g / 2#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort) v
        i
    let i1 ← g % 2#usize
    let digits ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
        s.digits i1
    let i2 ← g / 2#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec Std.U32) 2#usize)) picked i2
    let i3 ← g % 2#usize
    let (v1, index_mut_back1) ← Array.index_mut_usize a i3
    let (list, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) v1
    let s1 := alloc.vec.Vec.deref list
    let v3 ← batch.have s1
    let r1 ← seed_engine.run.Run.give_public r digits.have v3
    let r2 ← seed_engine.run.Run.give_picks r1 digits.picks list
    let a1 := index_mut_back1 v2
    let v4 := index_mut_back a1
    ok (cont (iter1, r2, v4))

/-- [yedoma::batch::{yedoma::batch::Batch}::picks_in]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.picks_in_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Sort)
  (picked : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1, picked1) => batch.Batch.picks_in_loop.body v iter1 r1
      picked1)
    (iter, r, picked)

/-- [yedoma::batch::{yedoma::batch::Batch}::picks_in]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.picks_in
  (self : batch.Batch) (i : Std.Usize) : Result batch.Batch := do
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let picked ←
    layout.Slot.picked seed_engine.run.Run.Insts.YedomaSignShown l
      self.layout.profile self.layout.order self.run
  let i1 := alloc.vec.Vec.len l.sorts
  let i2 ← 2#usize * i1
  let r ←
    batch.Batch.picks_in_loop { start := 0#usize, «end» := i2 } self.run
      l.sorts picked
  ok { self with run := r }

/-- [yedoma::batch::{yedoma::batch::Batch}::picks]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.picks_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i => let self1 ← batch.Batch.picks_in self i
              ok (cont (iter1, self1))

/-- [yedoma::batch::{yedoma::batch::Batch}::picks]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.picks_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.picks_loop.body iter1 self1)
    (iter, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::picks]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.picks (self : batch.Batch) : Result batch.Batch := do
  let i := alloc.vec.Vec.len self.layout.slots
  batch.Batch.picks_loop { start := 0#usize, «end» := i } self

/-- [yedoma::batch::{yedoma::batch::Batch}::of]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.of
  (self : batch.Batch) (a : Std.Usize) (part : Std.Usize) :
  Result batch.Held
  := do
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (Std.Usize × Std.Usize) 2#usize)) self.named a
  let (list, «at») ← Array.index_usize a1 part
  let v ← Array.index_usize self.held list
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Held) v «at»

/-- [yedoma::batch::{yedoma::batch::Batch}::led_values]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.led_values_loop.body
  (self : batch.Batch) (a : mldsa.ring.Matrix)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let h ← batch.Batch.of self x 0#usize
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) h.own
    let s := alloc.vec.Vec.deref v
    let h1 ← batch.Batch.of self x 1#usize
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) h1.own
    let s1 := alloc.vec.Vec.deref v1
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let v3 ← batch.times a s s1 v2
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::led_values]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.led_values_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (a : mldsa.ring.Matrix) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.led_values_loop.body self a iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::led_values]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.led_values
  (self : batch.Batch) (a : mldsa.ring.Matrix) (first : Std.Usize)
  (count1 : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← count1 * profile.LOW
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← first + count1
  batch.Batch.led_values_loop { start := first, «end» := i1 } self a out

/-- [yedoma::batch::{yedoma::batch::Batch}::led_points]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.led_points_loop.body
  (self : batch.Batch) (a : mldsa.ring.Matrix) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let h ← batch.Batch.of self x 0#usize
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) 
        h.summands
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v w
    let s := alloc.vec.Vec.deref v1
    let h1 ← batch.Batch.of self x 1#usize
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        h1.summands
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v2 w
    let s1 := alloc.vec.Vec.deref v3
    let out1 ← batch.times a s s1 out
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::led_points]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.led_points_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (a : mldsa.ring.Matrix) (w : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.Batch.led_points_loop.body self a w iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::led_points]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.led_points
  (self : batch.Batch) (a : mldsa.ring.Matrix) (first : Std.Usize)
  (count1 : Std.Usize) (w : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← count1 * profile.LOW
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← first + count1
  batch.Batch.led_points_loop { start := first, «end» := i1 } self a w out

/-- [yedoma::batch::{yedoma::batch::Batch}::led_word]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.led_word
  (self : batch.Batch) (a : mldsa.ring.Matrix)
  (run : (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize))) (w : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))
  := do
  let own ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U32)
  let (i, i1, v) := run
  let i2 := alloc.vec.Vec.len v
  let f ← i2 - 1#usize
  let points ←
    if w < f
    then batch.Batch.led_points self a i i1 w
    else ok (alloc.vec.Vec.new Std.U32)
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v w
  let b ← deal.Dealing.knows self.layout.dealing i3 self.me
  let own1 ← if b
             then batch.Batch.led_values self a i i1
             else ok own
  if w = f
  then
    let c ← profile.Profile.code self.layout.profile
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) own1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ← batch.last_words c s
    let v2 := deref_mut_back1 s1
    let own2 := deref_mut_back v2
    ok (points, own2)
  else ok (points, own1)

/-- [yedoma::batch::{yedoma::batch::Batch}::led]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.led_loop.body
  (self : batch.Batch) (a : mldsa.ring.Matrix) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U32)))) ((Slice (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numbers, sides))
  | some w =>
    let (points, own) ← batch.Batch.led_word self a (i, i1, v) w
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v w
    let (z, index_mut_back) ← Slice.index_mut_usize numbers i2
    let numbers1 := index_mut_back z
    let s ← Slice.update numbers1 i2 own
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v w
    let sides1 ← alloc.vec.Vec.push sides (i3, points)
    ok (cont (iter1, s, sides1))

/-- [yedoma::batch::{yedoma::batch::Batch}::led]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.led_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (a : mldsa.ring.Matrix) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, numbers1, sides1) => batch.Batch.led_loop.body self a i i1 v
      iter1 numbers1 sides1)
    (iter, numbers, sides)

/-- [yedoma::batch::{yedoma::batch::Batch}::led]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.led
  (self : batch.Batch) (a : mldsa.ring.Matrix)
  (run : (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize)))
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U32))))
  := do
  let (i, i1, v) := run
  let i2 := alloc.vec.Vec.len v
  batch.Batch.led_loop { start := 0#usize, «end» := i2 } self a i i1 v numbers
    sides

/-- [yedoma::batch::{yedoma::batch::Batch}::all_led]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.all_led_loop.body
  (self : batch.Batch) (a : mldsa.ring.Matrix)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize)))
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U32)))) ((Slice (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numbers, sides))
  | some k =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × (alloc.vec.Vec Std.Usize))) v k
    let (numbers1, sides1) ← batch.Batch.led self a t numbers sides
    ok (cont (iter1, numbers1, sides1))

/-- [yedoma::batch::{yedoma::batch::Batch}::all_led]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.all_led_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (a : mldsa.ring.Matrix)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize)))
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, numbers1, sides1) => batch.Batch.all_led_loop.body self a v
      iter1 numbers1 sides1)
    (iter, numbers, sides)

/-- [yedoma::batch::{yedoma::batch::Batch}::all_led]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.all_led
  (self : batch.Batch) (a : mldsa.ring.Matrix) (r : layout.Rounding)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U32))))
  := do
  let i := alloc.vec.Vec.len r.runs
  batch.Batch.all_led_loop { start := 0#usize, «end» := i } self a r.runs
    numbers sides

/-- [yedoma::batch::{yedoma::batch::Batch}::late_in]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.late_in
  (self : batch.Batch) (a : mldsa.ring.Matrix) (i : Std.Usize)
  (numbers : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result (batch.Batch × (Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))))
  := do
  let (_, s) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  match s.rounding with
  | none => ok (self, numbers, sides)
  | some r =>
    let (numbers1, sides1) ← batch.Batch.all_led self a r numbers sides
    let s1 := alloc.vec.Vec.deref r.opened
    let shift ← layout.opened self.run s1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut shift)
    let c ← profile.Profile.code self.layout.profile
    let i1 ← lines.rounding_constant c
    let s3 ← batch.less s2 i1
    let shift1 := deref_mut_back s3
    let b ← alloc.vec.Vec.is_empty Global shift1
    if b
    then ok (self, numbers1, sides1)
    else
      let i2 ← deal.Lines.count r.lines
      let shift2 ← alloc.vec.Vec.resize core.clone.CloneU32 shift1 i2 0#u32
      let s4 := alloc.vec.Vec.deref shift2
      let (r1, numbers2) ←
        deal.Dealing.absorb self.layout.dealing self.run self.me r.lines s4
          numbers1
      ok ({ self with run := r1 }, numbers2, sides1)

/-- [yedoma::batch::{yedoma::batch::Batch}::late]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.late_loop0.body
  (a : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Batch)
  (numbers : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32)))) (batch.Batch ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, numbers, sides))
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut numbers)
    let (self1, s1, sides1) ← batch.Batch.late_in self a i s sides
    let numbers1 := deref_mut_back s1
    ok (cont (iter1, self1, numbers1, sides1))

/-- [yedoma::batch::{yedoma::batch::Batch}::late]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.late_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (a : mldsa.ring.Matrix)
  (numbers : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result (batch.Batch × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, self1, numbers1, sides1) => batch.Batch.late_loop0.body a
      iter1 self1 numbers1 sides1)
    (iter, self, numbers, sides)

/-- [yedoma::batch::{yedoma::batch::Batch}::late]: loop body 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.late_loop1.body
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32)))
  (self : batch.Batch) :
  Result (ControlFlow ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32))) ×
    batch.Batch) batch.Batch)
  := do
  let (o, sides1) ← alloc.vec.Vec.pop Global sides
  match o with
  | none => ok (done self)
  | some p =>
    let (entry, points) := p
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Entry)
        self.layout.dealing.entries entry
    match e.side with
    | none => ok (cont (sides1, self))
    | some side =>
      let r ← seed_engine.run.Run.give_residues self.run side points
      ok (cont (sides1, { self with run := r }))

/-- [yedoma::batch::{yedoma::batch::Batch}::late]: loop 1:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.late_loop1
  (sides : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32)))
  (self : batch.Batch) :
  Result batch.Batch
  := do
  loop
    (fun (sides1, self1) => batch.Batch.late_loop1.body sides1 self1)
    (sides, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::late]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.late
  (self : batch.Batch) (a : mldsa.ring.Matrix) : Result batch.Batch := do
  let numbers ← deal.Dealing.blank self.layout.dealing
  let i := alloc.vec.Vec.len self.layout.slots
  let (self1, numbers1, sides) ←
    batch.Batch.late_loop0 { start := 0#usize, «end» := i } self a numbers
      (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U32)))
  let self2 ← batch.Batch.late_loop1 sides self1
  let s := alloc.vec.Vec.deref numbers1
  let r ← deal.Dealing.enter self2.layout.dealing self2.run self2.me true s
  ok { self2 with run := r }

/-- [yedoma::batch::{yedoma::batch::Batch}::minus]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.minus
  (self : batch.Batch) (a : mldsa.ring.Matrix)
  (t : (Std.Usize × Std.Usize × Std.Usize)) (form : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (first, count1, k) := t
  let v := alloc.vec.Vec.with_capacity Std.U32 profile.LOW
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i ← first + k
  let h ← batch.Batch.of self i 0#usize
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) h.y
  let s := alloc.vec.Vec.deref v1
  let i1 ← first + k
  let h1 ← batch.Batch.of self i1 1#usize
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) h1.y
  let s1 := alloc.vec.Vec.deref v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) x
  let v4 ← batch.times a s s1 v3
  let x1 := deref_mut_back v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) x1
  let s2 := alloc.vec.Vec.deref v5
  batch.subtract self.layout.profile count1 k s2 form

/-- [yedoma::batch::{yedoma::batch::Batch}::forms]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.forms_loop.body
  (self : batch.Batch) (a : mldsa.ring.Matrix) (first : Std.Usize)
  (count1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (form : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some k =>
    let form1 ← batch.Batch.minus self a (first, count1, k) form
    ok (cont (iter1, form1))

/-- [yedoma::batch::{yedoma::batch::Batch}::forms]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.forms_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (a : mldsa.ring.Matrix) (first : Std.Usize) (count1 : Std.Usize)
  (form : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, form1) => batch.Batch.forms_loop.body self a first count1
      iter1 form1)
    (iter, form)

/-- [yedoma::batch::{yedoma::batch::Batch}::forms]:
    Source: 'yedoma/src/batch.rs' -/
@[reducible]
def _root_.yedoma.batch.Batch.forms
  (self : batch.Batch) (a : mldsa.ring.Matrix) (first : Std.Usize)
  (count1 : Std.Usize) (form : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  batch.Batch.forms_loop { start := 0#usize, «end» := count1 } self a first
    count1 form

/-- [yedoma::batch::{yedoma::batch::Batch}::difference]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.difference
  (self : batch.Batch) (a : mldsa.ring.Matrix) (i : Std.Usize) :
  Result batch.Batch
  := do
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  match l.rounding with
  | none => ok self
  | some r =>
    let i1 := alloc.vec.Vec.len l.sorts
    let i2 ← i1 - 1#usize
    let low ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort)
        l.sorts i2
    let form ← deal.Dealing.mixed self.layout.dealing self.run r.lines
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) form
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← batch.Batch.forms self a low.first low.count s
    let s2 := alloc.vec.Vec.deref r.opened
    let v1 := deref_mut_back1 s1
    let form1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) form1
    let s3 := alloc.vec.Vec.deref v2
    let r1 ← layout.give_pieces self.run s2 s3
    ok { self with run := r1 }

/-- [yedoma::batch::{yedoma::batch::Batch}::differences]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.differences_loop.body
  (a : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← batch.Batch.difference self a i
    ok (cont (iter1, self1))

/-- [yedoma::batch::{yedoma::batch::Batch}::differences]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.differences_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (a : mldsa.ring.Matrix) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.differences_loop.body a iter1 self1)
    (iter, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::differences]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.differences
  (self : batch.Batch) (a : mldsa.ring.Matrix) : Result batch.Batch := do
  let i := alloc.vec.Vec.len self.layout.slots
  batch.Batch.differences_loop { start := 0#usize, «end» := i } self a

/-- [yedoma::batch::{yedoma::batch::Batch}::lines_in]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.lines_in
  (self : batch.Batch) (i : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × batch.Lined)
  := do
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let c ← profile.Profile.code self.layout.profile
  let leaders ← profile.Code.leaders c
  let v ←
    layout.Slot.places seed_engine.run.Run.Insts.YedomaSignShown l self.run
  let l1 ← batch.lined self.layout.dealing self.run l.nonces leaders
  ok (v, l1)

/-- [yedoma::batch::{yedoma::batch::Batch}::part]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.part
  (self : batch.Batch) (t : (Std.Usize × Std.Usize × Std.Usize))
  («from» : batch.Lined) (lines1 : Slice Std.U32) :
  Result batch.Held
  := do
  let (i, g, a) := t
  let code ← profile.Profile.code self.layout.profile
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let leaders ← profile.Code.leaders code
  let i1 ← lines.nonce_constant code
  let i2 ← i1 + mldsa.ring.Q
  let i3 ← profile.GAMMA1
  let i4 ← i2 - i3
  let constant ← i4 + 1#u32
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort)
      l.sorts g
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort)
      l.sorts g
  let i5 ← s1.first + a
  let n ← layout.new_part self.layout.order s.kind i5
  let p ← seed_engine.run.Run.impl.plan self.run
  let p1 ← seed_engine.program.Plan.impl.parties p
  let i6 ← profile.panel p1.preparers n.turn leaders
  let i7 ← i6 >>> self.me
  let i8 ← lift (i7 &&& 1#u32)
  let outside ← 1#u32 - i8
  let s2 := alloc.vec.Vec.deref l.top
  let v ← batch.shifts self.run s2 lines1 constant
  let s3 := alloc.vec.Vec.deref v
  batch.residues «from» lines1 s3 leaders outside

/-- [yedoma::batch::{yedoma::batch::Batch}::fill]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.fill
  (self : batch.Batch) (t : (Std.Usize × Std.Usize × Std.Usize))
  («from» : batch.Lined) (places : Slice Std.U32) :
  Result batch.Batch
  := do
  let (i, g, a) := t
  let sort1 ← batch.Batch.sort self i g
  let «at» ← layout.side sort1.kind
  let x ← sort1.first + a
  let s ← profile.Kind.shape sort1.kind
  let i1 ← a * s.places
  let i2 ← a + 1#usize
  let i3 ← i2 * s.places
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) places { start := i1, «end» := i3 }
  let held ← batch.Batch.part self t «from» s1
  let (v, index_mut_back) ← Array.index_mut_usize self.held «at»
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice batch.Held)
      v x
  let v1 := index_mut_back1 held
  let a1 := index_mut_back v1
  ok { self with held := a1 }

/-- [yedoma::batch::{yedoma::batch::Batch}::parts_of]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.parts_of_loop.body
  (i : Std.Usize) (g : Std.Usize) («from» : batch.Lined)
  (places : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some a =>
    let self1 ← batch.Batch.fill self (i, g, a) «from» places
    ok (cont (iter1, self1))

/-- [yedoma::batch::{yedoma::batch::Batch}::parts_of]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.parts_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (i : Std.Usize)
  (g : Std.Usize) («from» : batch.Lined) (places : Slice Std.U32) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.parts_of_loop.body i g «from» places
      iter1 self1)
    (iter, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::parts_of]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.parts_of
  (self : batch.Batch) (i : Std.Usize) (g : Std.Usize) («from» : batch.Lined)
  (places : Slice Std.U32) :
  Result batch.Batch
  := do
  let s ← batch.Batch.sort self i g
  match s.places with
  | none => ok self
  | some «by» =>
    let s1 ← batch.Batch.sort self i g
    let self1 ←
      batch.Batch.parts_of_loop { start := 0#usize, «end» := s1.count } self i
        g «from» places
    let s2 ← batch.Batch.sort self1 i g
    let list ← batch.in_lanes s2 places
    let r ← seed_engine.run.Run.give_picks self1.run «by» list
    ok { self1 with run := r }

/-- [yedoma::batch::{yedoma::batch::Batch}::nonces_in]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.nonces_in_loop.body
  (i : Std.Usize) (places : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  («from» : batch.Lined) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) places g
    let s := alloc.vec.Vec.deref v
    let self1 ← batch.Batch.parts_of self i g «from» s
    ok (cont (iter1, self1))

/-- [yedoma::batch::{yedoma::batch::Batch}::nonces_in]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.nonces_in_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (i : Std.Usize)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) («from» : batch.Lined) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.nonces_in_loop.body i places «from»
      iter1 self1)
    (iter, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::nonces_in]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.nonces_in
  (self : batch.Batch) (i : Std.Usize) : Result batch.Batch := do
  let (places, «from») ← batch.Batch.lines_in self i
  let i1 := alloc.vec.Vec.len places
  batch.Batch.nonces_in_loop { start := 0#usize, «end» := i1 } self i places
    «from»

/-- [yedoma::batch::{yedoma::batch::Batch}::nonces]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.nonces_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (_, s) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        layout.Slot)) self.layout.slots i
    if s.nonces.groups > 0#usize
    then let self1 ← batch.Batch.nonces_in self i
         ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [yedoma::batch::{yedoma::batch::Batch}::nonces]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.nonces_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.nonces_loop.body iter1 self1)
    (iter, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::nonces]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.nonces (self : batch.Batch) : Result batch.Batch := do
  let i := alloc.vec.Vec.len self.layout.slots
  batch.Batch.nonces_loop { start := 0#usize, «end» := i } self

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_numbers]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.gate_numbers_loop.body
  (r : seed_engine.run.Run) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.program.Wire)) v i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v2 b
    let s1 ← seed_engine.run.Run.known_bits r w
    let i1 ← 1#u32 <<< b
    let s2 ← deal.add_plane s s1 i1
    let v3 := deref_mut_back1 s2
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_numbers]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.gate_numbers_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.gate_numbers_loop.body r i v iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_numbers]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.gate_numbers
  (self : batch.Batch) (t : Std.Usize) (i : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let g ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.GateRun)
      self.layout.gates t
  let p ← seed_engine.run.Run.impl.plan self.run
  let i1 ← seed_engine.program.Plan.count p g.mu
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  batch.Batch.gate_numbers_loop
    { start := 0#usize, «end» := profile.GATE_BITS } self.run i g.bits out

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_side]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.gate_side
  (self : batch.Batch) (t : Std.Usize) : Result batch.Batch := do
  let gr ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.GateRun)
      self.layout.gates t
  let gr1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.GateRun)
      self.layout.gates t
  let gr2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.GateRun)
      self.layout.gates t
  let (_, reply) := gr2.sum
  let s ← seed_engine.run.Run.residues self.run gr1.mu
  let s1 ← seed_engine.run.Run.public_residues self.run reply
  let side ← batch.sum s s1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.gates
  let «from» := alloc.vec.Vec.len v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.gates
  let s2 := alloc.vec.Vec.deref side
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v1 s2
  let i ← gr.set >>> self.me
  let i1 ← lift (i &&& 1#u32)
  let (p, z) ←
    if i1 = 0#u32
    then
      do
      let z1 := deref_mut_back v2
      let values ←
        batch.Batch.gate_numbers { self with gates := z1 } t
          self.layout.profile.f
      let (v3, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z1
      let (s3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U32) v3 { start := «from» }
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) values
      let s4 := alloc.vec.Vec.deref v4
      let i2 ← seed_engine.fq.phi_at gr.set self.me 0#usize
      let s5 ← batch.add_scaled s3 s4 i2
      let v5 := index_mut_back s5
      let z2 := deref_mut_back1 v5
      ok (self.layout.profile, z2)
    else let z1 := deref_mut_back v2
         ok (self.layout.profile, z1)
  let gr3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.GateRun)
      self.layout.gates t
  let r ← seed_engine.run.Run.give_residues self.run gr3.side side
  ok
    {
      self
        with
        run := r, layout := { self.layout with profile := p }, gates := z
    }

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_sides]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.gate_sides_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some t => let self1 ← batch.Batch.gate_side self t
              ok (cont (iter1, self1))

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_sides]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.gate_sides_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.gate_sides_loop.body iter1 self1)
    (iter, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_sides]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.gate_sides (self : batch.Batch) : Result batch.Batch := do
  let i ← self.layout.order.gates * profile.LOW
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := alloc.vec.Vec.len self.layout.gates
  batch.Batch.gate_sides_loop { start := 0#usize, «end» := i1 }
    { self with gates := z }

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_term]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.gate_term
  (self : batch.Batch) (t : Std.Usize) (rank : Std.Usize) :
  Result batch.Batch
  := do
  let p ← seed_engine.run.Run.impl.plan self.run
  let p1 ← seed_engine.program.Plan.impl.parties p
  let i ← self.layout.profile.f + 1#usize
  let i1 ← profile.panel p1.preparers t i
  let i2 ← seed_engine.fq.lagrange i1 self.me
  let weight ← mldsa.ring.sub 0#u32 i2
  let own ← batch.Batch.gate_numbers self t rank
  let i3 ← lift (UScalar.cast_fromBool .U32 (rank < self.layout.profile.f))
  let leads ← core.num.U32.wrapping_neg i3
  let gr ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.GateRun)
      self.layout.gates t
  let s ← seed_engine.run.Run.residues self.run gr.mu
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) own
  let s1 := alloc.vec.Vec.deref v
  let out ← batch.terms s s1 weight leads
  let gr1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.GateRun)
      self.layout.gates t
  let (p2, _) := gr1.sum
  let r ← seed_engine.run.Run.hand_residues self.run p2 out
  ok { self with run := r }

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_terms]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.gate_terms_loop.body
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← i / each
    let gr ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        layout.GateRun) self.layout.gates i1
    let i2 ← i % each
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        gr.senders i2
    if i3 = self.me
    then
      let i4 ← i / each
      let i5 ← i % each
      let self1 ← batch.Batch.gate_term self i4 i5
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_terms]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.gate_terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (each : Std.Usize) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.gate_terms_loop.body each iter1 self1)
    (iter, self)

/-- [yedoma::batch::{yedoma::batch::Batch}::gate_terms]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.gate_terms (self : batch.Batch) : Result batch.Batch := do
  let each ← self.layout.profile.f + 1#usize
  let i := alloc.vec.Vec.len self.layout.gates
  let i1 ← i * each
  batch.Batch.gate_terms_loop { start := 0#usize, «end» := i1 } self each

/-- [yedoma::batch::{yedoma::batch::Batch}::first]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.first_loop.body
  (self : batch.Batch) :
  Result (ControlFlow batch.Batch (seed_engine.run.Run × profile.Profile ×
    items.Order × deal.Dealing × (alloc.vec.Vec (Std.Usize × layout.Slot)) ×
    (alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize)) ×
    (alloc.vec.Vec layout.GateRun) × (alloc.vec.Vec (seed_engine.program.Picks
    × (alloc.vec.Vec Std.U32))) × (Array Std.Usize 4#usize) × Std.Usize ×
    (Array (alloc.vec.Vec batch.Held) 3#usize) × (alloc.vec.Vec (Array
    (Std.Usize × Std.Usize) 2#usize)) × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))))
  := do
  let (o, v) ← alloc.vec.Vec.pop Global self.layout.lists
  match o with
  | none =>
    ok (done (self.run, self.layout.profile, self.layout.order,
      self.layout.dealing, self.layout.slots, self.layout.powers,
      self.layout.gates, v, self.layout.rounds, self.me, self.held, self.named,
      self.gates))
  | some p =>
    let (picks, lanes) := p
    let r ← seed_engine.run.Run.give_picks self.run picks lanes
    ok (cont { self with run := r, layout := { self.layout with lists := v } })

/-- [yedoma::batch::{yedoma::batch::Batch}::first]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.first_loop
  (self : batch.Batch) :
  Result (seed_engine.run.Run × profile.Profile × items.Order × deal.Dealing ×
    (alloc.vec.Vec (Std.Usize × layout.Slot)) × (alloc.vec.Vec (Array
    (alloc.vec.Vec seed_engine.program.Wire) 3#usize)) × (alloc.vec.Vec
    layout.GateRun) × (alloc.vec.Vec (seed_engine.program.Picks ×
    (alloc.vec.Vec Std.U32))) × (Array Std.Usize 4#usize) × Std.Usize × (Array
    (alloc.vec.Vec batch.Held) 3#usize) × (alloc.vec.Vec (Array (Std.Usize ×
    Std.Usize) 2#usize)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun self1 => batch.Batch.first_loop.body self1)
    self

/-- [yedoma::batch::{yedoma::batch::Batch}::first]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.first (self : batch.Batch) : Result batch.Batch := do
  let (r, p, o, d, v, v1, v2, v3, a, i, a1, v4, z) ←
    batch.Batch.first_loop self
  let s ←
    lift (Array.to_slice
      (Std.Array.empty (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  let r1 ← deal.Dealing.enter d r i false s
  batch.Batch.gate_terms
    {
      run := r1,
      layout :=
        {
          profile := p,
          order := o,
          dealing := d,
          slots := v,
          powers := v1,
          gates := v2,
          lists := v3,
          rounds := a
        },
      me := i,
      held := a1,
      named := v4,
      gates := z
    }

/-- [yedoma::batch::{yedoma::batch::Batch}::work]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.work
  (self : batch.Batch) (group : key.Group) : Result batch.Batch := do
  let done1 ← seed_engine.run.Run.impl.done self.run
  let c ← profile.Profile.code self.layout.profile
  let i ← profile.Code.leaders c
  let opens ← lift (UScalar.cast_fromBool .Usize (i = 0#usize))
  let self1 ← if done1 = 0#usize
              then batch.Batch.first self
              else ok self
  let self2 ←
    if done1 = 1#usize
    then batch.Batch.gate_sides self1
    else ok self1
  let i1 ← Array.index_usize self.layout.rounds 0#usize
  let self3 ←
    if done1 = i1
    then if done1 > 0#usize
         then batch.Batch.nonces self2
         else ok self2
    else ok self2
  let i2 ← Array.index_usize self.layout.rounds 1#usize
  let (self4, group1) ←
    if done1 = i2
    then
      if opens = 1#usize
      then
        do
        let self5 ← batch.Batch.differences self3 group.a
        ok (self5, group)
      else ok (self3, group)
    else ok (self3, group)
  let i3 ← Array.index_usize self.layout.rounds 1#usize
  let i4 ← i3 + opens
  let self5 ← if done1 = i4
              then batch.Batch.late self4 group1.a
              else ok self4
  let i5 ← Array.index_usize self.layout.rounds 2#usize
  let self6 ← if done1 = i5
              then batch.Batch.picks self5
              else ok self5
  let i6 ← Array.index_usize self.layout.rounds 3#usize
  if done1 = i6
  then batch.Batch.digits self6
  else ok self6

/-- [yedoma::batch::{yedoma::batch::Batch}::step]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.step
  (self : batch.Batch) (group : key.Group) (keys : seed_engine.keys.Keys)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    batch.Batch)
  := do
  let (r, r1) ← seed_engine.run.Run.take self.run keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let self1 ← batch.Batch.work { self with run := r1 } group
    let (r2, r3) ← seed_engine.run.Run.send self1.run keys
    ok (r2, { self1 with run := r3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r2, { self with run := r1 })

/-- [yedoma::batch::{yedoma::batch::Batch}::waits_for_verdict]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.waits_for_verdict (self : batch.Batch) : Result Bool := do
  seed_engine.run.Run.waits_for_verdict self.run

/-- [yedoma::batch::{yedoma::batch::Batch}::sorts]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.sorts
  (self : batch.Batch) (i : Std.Usize) : Result Std.Usize := do
  let (_, s) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  ok (alloc.vec.Vec.len s.sorts)

/-- [yedoma::batch::{yedoma::batch::Batch}::hot]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.hot_loop.body
  (r : seed_engine.run.Run) (table : Slice (alloc.vec.Vec Std.U32))
  (powers : alloc.vec.Vec seed_engine.program.Wire) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s := alloc.vec.Vec.deref powers
    let v ← Slice.index_usize table k
    let s1 := alloc.vec.Vec.deref v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← k * count1
    let i1 ← k + 1#usize
    let i2 ← i1 * count1
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v1 { start := i, «end» := i2 }
    let s3 ← batch.evaluate r s s1 s2
    let v2 := index_mut_back s3
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::hot]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.hot_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (table : Slice (alloc.vec.Vec Std.U32))
  (powers : alloc.vec.Vec seed_engine.program.Wire) (count1 : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.hot_loop.body r table powers count1 iter1
      out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::hot]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.hot
  (self : batch.Batch) (r : Std.Usize) (b : Std.Usize)
  (table : Slice (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec seed_engine.program.Wire) 3#usize)) self.layout.powers r
  let powers ← Array.index_usize a b
  let s := alloc.vec.Vec.deref powers
  let count1 ← batch.lanes_of self.run s
  let i := Slice.len table
  let i1 ← i * count1
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len table
  batch.Batch.hot_loop { start := 0#usize, «end» := i2 } self.run table powers
    count1 out

/-- [yedoma::batch::{yedoma::batch::Batch}::all_hot]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.all_hot_loop.body
  (self : batch.Batch)
  (tables : Array (alloc.vec.Vec (alloc.vec.Vec Std.U32)) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 3#usize
    let i2 ← i % 3#usize
    let i3 ← i % 3#usize
    let v ← Array.index_usize tables i3
    let s := alloc.vec.Vec.deref v
    let z ← batch.Batch.hot self i1 i2 s
    let out1 ← alloc.vec.Vec.push out z
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::all_hot]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.all_hot_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (tables : Array (alloc.vec.Vec (alloc.vec.Vec Std.U32)) 3#usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.all_hot_loop.body self tables iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::all_hot]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.all_hot
  (self : batch.Batch) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let v ← batch.lagrange 16#usize
  let v1 ← batch.lagrange 32#usize
  let v2 ← batch.lagrange 64#usize
  let i ← batch.Batch.slots self
  let i1 ← 3#usize * i
  batch.Batch.all_hot_loop { start := 0#usize, «end» := i1 } self
    (Array.make 3#usize [ v, v1, v2 ]) (alloc.vec.Vec.new (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))

/-- [yedoma::batch::{yedoma::batch::Batch}::vectors]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.vectors_loop.body
  (self : batch.Batch) (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (o : Option seed_engine.program.Picks) (v : alloc.vec.Vec layout.Digits)
  (i2 : Std.Usize) (o1 : Option seed_engine.program.Wire) (a : Std.Usize)
  (size : Std.Usize) (hot : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (digits : layout.Digits) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some j =>
    let i3 ← j * i1
    let lane ← i3 + a
    let i4 ←
      layout.Sort.short_slot
        {
          kind := k,
          first := i,
          count := i1,
          places := o,
          digits := v,
          «from» := i2,
          lambda := o1
        } self.layout.profile self.layout.order lane
    let i5 ← 3#usize * i4
    let i6 ← i5 + digits.bits
    let «at» ← i6 - 4#usize
    let s := alloc.vec.Vec.deref digits.theta
    let i7 ←
      layout.number seed_engine.run.Run.Insts.YedomaSignShown self.run s lane
    let theta ← lift (UScalar.cast .Usize i7)
    let z ← Slice.index_usize hot «at»
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        digits.at lane
    let z1 ← Slice.index_usize hot «at»
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let i9 := alloc.vec.Vec.len v2
    let i10 ← i9 >>> digits.bits
    let out1 ← batch.entries s1 theta (i8, i10) size out
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::vectors]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.vectors_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (o : Option seed_engine.program.Picks) (v : alloc.vec.Vec layout.Digits)
  (i2 : Std.Usize) (o1 : Option seed_engine.program.Wire) (a : Std.Usize)
  (size : Std.Usize) (hot : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (digits : layout.Digits) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.Batch.vectors_loop.body self k i i1 o v i2 o1 a
      size hot digits iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::vectors]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.vectors
  (self : batch.Batch) (sort1 : layout.Sort) (a : Std.Usize) (side : Std.Usize)
  (size : Std.Usize) (hot : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← profile.Kind.shape sort1.kind
  let digits ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
      sort1.digits side
  let i ← s.slots * size
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  batch.Batch.vectors_loop { start := 0#usize, «end» := s.slots } self
    sort1.kind sort1.first sort1.count sort1.places sort1.digits sort1.from
    sort1.lambda a size hot digits out

/-- [yedoma::batch::{yedoma::batch::Batch}::masks]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.masks_loop.body
  (l : layout.Slot) (i : Std.Usize) (i1 : Std.Usize) (a : Std.Usize)
  (zeta : Slice Std.U32) (constant : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i2 ← j * i
    let i3 ← i1 + i2
    let i4 ← i3 + a
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        l.mask_of i4
    let line ← lift (UScalar.cast .Usize i5)
    let i6 ← Slice.index_usize zeta line
    let i7 ← seed_engine.fp.add i6 constant
    let i8 ← seed_engine.fp.sub 0#u32 i7
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::masks]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.masks_loop
  (iter : core.ops.range.Range Std.Usize) (l : layout.Slot) (i : Std.Usize)
  (i1 : Std.Usize) (a : Std.Usize) (zeta : Slice Std.U32) (constant : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.Batch.masks_loop.body l i i1 a zeta constant
      iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::masks]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.masks
  (self : batch.Batch) (l : layout.Slot) (sort1 : layout.Sort) (a : Std.Usize)
  (zeta : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← profile.Kind.shape sort1.kind
  let code ← profile.Profile.code self.layout.profile
  let i ← lines.short_constant code
  let i1 ← lines.mask_constant sort1.kind
  let i2 ← i + i1
  let constant ← i2 % seed_engine.fp.MOD
  let out := alloc.vec.Vec.with_capacity Std.U32 s.slots
  batch.Batch.masks_loop { start := 0#usize, «end» := s.slots } l sort1.count
    sort1.from a zeta constant out

/-- [yedoma::batch::{yedoma::batch::Batch}::near]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.near
  (self : batch.Batch) (p : (Std.Usize × layout.Slot)) (sort1 : layout.Sort)
  (a : Std.Usize) (hot : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (zeta : Slice Std.U32) :
  Result items.Near
  := do
  let (s, l) := p
  let shape ← profile.Kind.shape sort1.kind
  let p1 ← seed_engine.run.Run.impl.plan self.run
  let t ← seed_engine.program.Plan.impl.terms p1
  let s1 ← seed_engine.keys.Terms.small t
  let i ← sort1.from + a
  let i1 ← core.num.Usize.div_ceil shape.slots 64#usize
  let i2 ← s1.m * i1
  let lambda ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let (o, lambda1) ←
    match sort1.lambda with
    | none => ok (none, lambda)
    | some w =>
      do
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lambda)
      let s3 ← seed_engine.run.Run.bits self.run w
      let s4 ← batch.strided s2 0#usize s3 s1.m (a, sort1.count, shape.slots)
      let lambda2 := deref_mut_back s4
      ok (sort1.lambda, lambda2)
  let i3 ← profile.Shape.rows shape
  let v ← batch.Batch.vectors self { sort1 with lambda := o } a 1#usize i3 hot
  let i4 ← 1#usize <<< shape.inner
  let v1 ← batch.Batch.vectors self { sort1 with lambda := o } a 0#usize i4 hot
  let v2 ← batch.Batch.masks self l { sort1 with lambda := o } a zeta
  let s2 := alloc.vec.Vec.deref l.high
  let v3 ← batch.table self.run s2 s1.m (i, sort1.count, shape.slots)
  let s3 := alloc.vec.Vec.deref l.low
  let v4 ← batch.table self.run s3 s1.m (i, sort1.count, shape.slots)
  ok
    {
      slot := s,
      a := v,
      b := v1,
      zeta := v2,
      lambda := lambda1,
      high := v3,
      low := v4
    }

/-- [yedoma::batch::{yedoma::batch::Batch}::top]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.top_loop.body
  (r : seed_engine.run.Run) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool)
  (b2 : Bool) (s : sealed.Seals) (r1 : layout.Rounding) (a : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s1 =>
    let (_, i6) ←
      profile.Profile.top
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } s1
    let v ← batch.top_in r r1 m s1 a i6
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::top]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.top_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (r1 : layout.Rounding) (a : Std.Usize) (m : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.top_loop.body r i i1 i2 i3 i4 i5 b b1 b2
      s r1 a m iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::top]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.top
  (self : batch.Batch) (r : layout.Rounding) (a : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let p ← seed_engine.run.Run.impl.plan self.run
  let t ← seed_engine.program.Plan.impl.terms p
  let s ← seed_engine.keys.Terms.small t
  batch.Batch.top_loop { start := 0#usize, «end» := self.layout.profile.slots }
    self.run self.layout.profile.n self.layout.profile.f self.layout.profile.m
    self.layout.profile.t self.layout.profile.approvers
    self.layout.profile.slots self.layout.profile.fixed
    self.layout.profile.flat self.layout.profile.approval
    self.layout.profile.seals r a s.m (alloc.vec.Vec.new (alloc.vec.Vec
    Std.U64))

/-- [yedoma::batch::{yedoma::batch::Batch}::mask_lines]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.mask_lines
  (self : batch.Batch) (i : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let (_, s) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  deal.Dealing.mixed self.layout.dealing self.run s.masks

/-- [yedoma::batch::{yedoma::batch::Batch}::origin]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.origin
  (self : batch.Batch) (index : Std.Usize) : Result items.Origin := do
  let rid ← seed_engine.run.Run.impl.rid self.run
  let p ← seed_engine.run.Run.impl.plan self.run
  let p1 ← seed_engine.program.Plan.impl.parties p
  ok
    { rid, index, preparers := p1.preparers, online := self.layout.order.online
    }

/-- [yedoma::batch::{yedoma::batch::Batch}::made_low]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made_low
  (self : batch.Batch) (t : (Std.Usize × Std.Usize × Std.Usize))
  (good : Slice Bool) (read : batch.Read) :
  Result (Option items.Low)
  := do
  let (i, g, a) := t
  let (s, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let sort1 ← batch.Batch.sort self i g
  let i1 ← sort1.first + a
  let b ← Slice.index_usize good i1
  if b
  then
    let i2 ← sort1.first + a
    let i3 ← items.Order.index self.layout.order profile.Kind.Low i2
    let origin ← batch.Batch.origin self i3
    match l.rounding with
    | none => ok none
    | some r =>
      let s1 := alloc.vec.Vec.deref read.hot
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) read.zeta
      let s2 := alloc.vec.Vec.deref v
      let near ← batch.Batch.near self (s, l) sort1 a s1 s2
      let v1 ← batch.Batch.top self r a
      ok (some { origin, w1 := v1, near })
  else ok none

/-- [yedoma::batch::{yedoma::batch::Batch}::made_lows]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.made_lows_loop.body
  (self : batch.Batch) (i : Std.Usize) (g : Std.Usize) (good : Slice Bool)
  (read : batch.Read) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option items.Low)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option items.Low))) (alloc.vec.Vec (Option items.Low)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let o1 ← batch.Batch.made_low self (i, g, a) good read
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::made_lows]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.made_lows_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (i : Std.Usize)
  (g : Std.Usize) (good : Slice Bool) (read : batch.Read)
  (out : alloc.vec.Vec (Option items.Low)) :
  Result (alloc.vec.Vec (Option items.Low))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.made_lows_loop.body self i g good read
      iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::made_lows]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made_lows
  (self : batch.Batch) (i : Std.Usize) (g : Std.Usize) (good : Slice Bool)
  (read : batch.Read) (out : alloc.vec.Vec (Option items.Low)) :
  Result (alloc.vec.Vec (Option items.Low))
  := do
  let s ← batch.Batch.sort self i g
  batch.Batch.made_lows_loop { start := 0#usize, «end» := s.count } self i g
    good read out

/-- [yedoma::batch::{yedoma::batch::Batch}::new_item]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.new_item
  (self : batch.Batch) (kind : profile.Kind) (x : Std.Usize)
  (near : items.Near) :
  Result items.Part
  := do
  let i ← layout.side kind
  let v ← Array.index_usize self.held i
  let held ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Held) v x
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) held.y
  let s := alloc.vec.Vec.deref v1
  let y ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
      held.summands
  let s1 := alloc.vec.Vec.deref v2
  let summands ←
    alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneU32)
      s1
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) held.own
  let s2 := alloc.vec.Vec.deref v3
  let own ← alloc.slice.Slice.to_vec core.clone.CloneU32 s2
  let i1 ← items.Order.index self.layout.order kind x
  let o ← batch.Batch.origin self i1
  let n ← layout.new_part self.layout.order kind x
  ok { origin := o, kind, new := n, y, summands, own, near }

/-- [yedoma::batch::{yedoma::batch::Batch}::made_part]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made_part
  (self : batch.Batch) (t : (Std.Usize × Std.Usize × Std.Usize))
  (good : Slice Bool) (read : batch.Read) :
  Result (Option items.Part)
  := do
  let (i, g, a) := t
  let (s, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.layout.slots i
  let sort1 ← batch.Batch.sort self i g
  let i1 ← sort1.first + a
  let b ← Slice.index_usize good i1
  if b
  then
    let s1 := alloc.vec.Vec.deref read.hot
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) read.zeta
    let s2 := alloc.vec.Vec.deref v
    let near ← batch.Batch.near self (s, l) sort1 a s1 s2
    let i2 ← sort1.first + a
    let p ← batch.Batch.new_item self sort1.kind i2 near
    ok (some p)
  else ok none

/-- [yedoma::batch::{yedoma::batch::Batch}::made_parts]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.made_parts_loop.body
  (self : batch.Batch) (i : Std.Usize) (g : Std.Usize) (good : Slice Bool)
  (read : batch.Read) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option items.Part)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option items.Part))) (alloc.vec.Vec (Option items.Part)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let o1 ← batch.Batch.made_part self (i, g, a) good read
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::made_parts]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.made_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (i : Std.Usize)
  (g : Std.Usize) (good : Slice Bool) (read : batch.Read)
  (out : alloc.vec.Vec (Option items.Part)) :
  Result (alloc.vec.Vec (Option items.Part))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.made_parts_loop.body self i g good read
      iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::made_parts]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made_parts
  (self : batch.Batch) (i : Std.Usize) (g : Std.Usize) (good : Slice Bool)
  (read : batch.Read) (out : alloc.vec.Vec (Option items.Part)) :
  Result (alloc.vec.Vec (Option items.Part))
  := do
  let s ← batch.Batch.sort self i g
  batch.Batch.made_parts_loop { start := 0#usize, «end» := s.count } self i g
    good read out

/-- [yedoma::batch::{yedoma::batch::Batch}::made_of]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made_of
  (self : batch.Batch) (i : Std.Usize) (g : Std.Usize)
  (whole : Array (alloc.vec.Vec Bool) 3#usize) (read : batch.Read)
  (made : items.Made) :
  Result items.Made
  := do
  let s ← batch.Batch.sort self i g
  match s.kind with
  | profile.Kind.Low =>
    let v ← Array.index_usize whole 2#usize
    let s1 := alloc.vec.Vec.deref v
    let v1 ← batch.Batch.made_lows self i g s1 read made.attempts
    ok { made with attempts := v1 }
  | profile.Kind.Kept =>
    let v ← Array.index_usize whole 0#usize
    let s1 := alloc.vec.Vec.deref v
    let v1 ← batch.Batch.made_parts self i g s1 read made.kept
    ok { made with kept := v1 }
  | profile.Kind.Fresh =>
    let v ← Array.index_usize whole 1#usize
    let s1 := alloc.vec.Vec.deref v
    let v1 ← batch.Batch.made_parts self i g s1 read made.fresh
    ok { made with fresh := v1 }

/-- [yedoma::batch::{yedoma::batch::Batch}::made_in]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.made_in_loop.body
  (self : batch.Batch) (i : Std.Usize)
  (whole : Array (alloc.vec.Vec Bool) 3#usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (made : items.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Made)
    items.Made)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done made)
  | some g =>
    let made1 ← batch.Batch.made_of self i g whole { hot := v, zeta := z } made
    ok (cont (iter1, made1))

/-- [yedoma::batch::{yedoma::batch::Batch}::made_in]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.made_in_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (i : Std.Usize)
  (whole : Array (alloc.vec.Vec Bool) 3#usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (made : items.Made) :
  Result items.Made
  := do
  loop
    (fun (iter1, made1) => batch.Batch.made_in_loop.body self i whole v z iter1
      made1)
    (iter, made)

/-- [yedoma::batch::{yedoma::batch::Batch}::made_in]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made_in
  (self : batch.Batch) (i : Std.Usize)
  (whole : Array (alloc.vec.Vec Bool) 3#usize) (read : batch.Read)
  (made : items.Made) :
  Result (batch.Read × items.Made)
  := do
  let z ← batch.Batch.mask_lines self i
  let i1 ← batch.Batch.sorts self i
  let made1 ←
    batch.Batch.made_in_loop { start := 0#usize, «end» := i1 } self i whole
      read.hot z made
  ok ({ read with zeta := z }, made1)

/-- [yedoma::batch::{yedoma::batch::Batch}::made_all]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.made_all_loop.body
  (r : seed_engine.run.Run) (p : profile.Profile) (o : items.Order)
  (d : deal.Dealing) (v : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v2 : alloc.vec.Vec layout.GateRun)
  (v3 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) (i : Std.Usize)
  (a1 : Array (alloc.vec.Vec batch.Held) 3#usize)
  (v4 : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (whole : Array (alloc.vec.Vec Bool) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (read : batch.Read)
  (made : items.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Read ×
    items.Made) (batch.Read × items.Made))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (read, made))
  | some i1 =>
    let (read1, made1) ←
      batch.Batch.made_in
        {
          run := r,
          layout :=
            {
              profile := p,
              order := o,
              dealing := d,
              slots := v,
              powers := v1,
              gates := v2,
              lists := v3,
              rounds := a
            },
          me := i,
          held := a1,
          named := v4,
          gates := z
        } i1 whole read made
    ok (cont (iter1, read1, made1))

/-- [yedoma::batch::{yedoma::batch::Batch}::made_all]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.made_all_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (p : profile.Profile) (o : items.Order) (d : deal.Dealing)
  (v : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v2 : alloc.vec.Vec layout.GateRun)
  (v3 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) (i : Std.Usize)
  (a1 : Array (alloc.vec.Vec batch.Held) 3#usize)
  (v4 : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (whole : Array (alloc.vec.Vec Bool) 3#usize) (read : batch.Read)
  (made : items.Made) :
  Result (batch.Read × items.Made)
  := do
  loop
    (fun (iter1, read1, made1) => batch.Batch.made_all_loop.body r p o d v v1
      v2 v3 a i a1 v4 z whole iter1 read1 made1)
    (iter, read, made)

/-- [yedoma::batch::{yedoma::batch::Batch}::made_all]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made_all
  (self : batch.Batch) (whole : Array (alloc.vec.Vec Bool) 3#usize)
  (read : batch.Read) (made : items.Made) :
  Result (batch.Read × items.Made)
  := do
  let i := alloc.vec.Vec.len self.layout.slots
  batch.Batch.made_all_loop { start := 0#usize, «end» := i } self.run
    self.layout.profile self.layout.order self.layout.dealing self.layout.slots
    self.layout.powers self.layout.gates self.layout.lists self.layout.rounds
    self.me self.held self.named self.gates whole read made

/-- [yedoma::batch::{yedoma::batch::Batch}::gate]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.gate
  (self : batch.Batch) (i : Std.Usize) : Result items.Gate := do
  let i1 ← items.Order.gate self.layout.order i
  let origin ← batch.Batch.origin self i1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.gates
  let i2 ← i * profile.LOW
  let i3 ← i + 1#usize
  let i4 ← i3 * profile.LOW
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v
      { start := i2, «end» := i4 }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  ok { origin, m := v1 }

/-- [yedoma::batch::{yedoma::batch::Batch}::made_gates]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Batch.made_gates_loop.body
  (r : seed_engine.run.Run) (p : profile.Profile) (i : Std.U32)
  (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (d : deal.Dealing) (v3 : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v4 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v5 : alloc.vec.Vec layout.GateRun)
  (v6 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) (i2 : Std.Usize)
  (a1 : Array (alloc.vec.Vec batch.Held) 3#usize)
  (v7 : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec items.Gate) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Gate)) (alloc.vec.Vec items.Gate))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i3 =>
    let g ←
      batch.Batch.gate
        {
          run := r,
          layout :=
            {
              profile := p,
              order :=
                {
                  online := i,
                  kept := v,
                  fresh := v1,
                  attempts := v2,
                  gates := i1
                },
              dealing := d,
              slots := v3,
              powers := v4,
              gates := v5,
              lists := v6,
              rounds := a
            },
          me := i2,
          held := a1,
          named := v7,
          gates := z
        } i3
    let out1 ← alloc.vec.Vec.push out g
    ok (cont (iter1, out1))

/-- [yedoma::batch::{yedoma::batch::Batch}::made_gates]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Batch.made_gates_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (p : profile.Profile) (i : Std.U32) (v : alloc.vec.Vec items.New)
  (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (d : deal.Dealing) (v3 : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v4 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v5 : alloc.vec.Vec layout.GateRun)
  (v6 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) (i2 : Std.Usize)
  (a1 : Array (alloc.vec.Vec batch.Held) 3#usize)
  (v7 : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec items.Gate) :
  Result (alloc.vec.Vec items.Gate)
  := do
  loop
    (fun (iter1, out1) => batch.Batch.made_gates_loop.body r p i v v1 v2 i1 d
      v3 v4 v5 v6 a i2 a1 v7 z iter1 out1)
    (iter, out)

/-- [yedoma::batch::{yedoma::batch::Batch}::made_gates]:
    Source: 'yedoma/src/batch.rs' -/
@[reducible]
def _root_.yedoma.batch.Batch.made_gates
  (self : batch.Batch) : Result (alloc.vec.Vec items.Gate) := do
  batch.Batch.made_gates_loop
    { start := 0#usize, «end» := self.layout.order.gates } self.run
    self.layout.profile self.layout.order.online self.layout.order.kept
    self.layout.order.fresh self.layout.order.attempts self.layout.order.gates
    self.layout.dealing self.layout.slots self.layout.powers self.layout.gates
    self.layout.lists self.layout.rounds self.me self.held self.named
    self.gates (alloc.vec.Vec.new items.Gate)

/-- [yedoma::batch::{yedoma::batch::Batch}::made]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.made
  (self : batch.Batch) (digest : Array Std.U8 64#usize) :
  Result items.Made
  := do
  let whole ←
    layout.Layout.whole seed_engine.run.Run.Insts.YedomaSignShown self.layout
      self.run
  let gates1 ← batch.Batch.made_gates self
  let v ← batch.Batch.all_hot self
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U32)
  let (_, made) ←
    batch.Batch.made_all self whole { hot := v, zeta := z }
      {
        digest,
        kept := (alloc.vec.Vec.new (Option items.Part)),
        fresh := (alloc.vec.Vec.new (Option items.Part)),
        attempts := (alloc.vec.Vec.new (Option items.Low)),
        gates := gates1
      }
  ok made

/-- [yedoma::batch::{yedoma::batch::Batch}::finish]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Batch.finish
  (self : batch.Batch) (reply : Slice Std.U8) :
  Result (core.result.Result items.Made seed_engine.Abort)
  := do
  let (r, r1) ← seed_engine.run.Run.finish self.run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let m ← batch.Batch.made { self with run := r1 } val
    ok (core.result.Result.Ok m)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      items.Made (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::batch::{yedoma::batch::Watch}::begin]: loop body 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop_body]
def _root_.yedoma.batch.Watch.begin_loop.body
  (carried : Slice (items.Origin × items.New))
  (iter : core.ops.range.Range Std.Usize) (news : alloc.vec.Vec items.New) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.New)) (alloc.vec.Vec items.New))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done news)
  | some i =>
    let (_, n) ← Slice.index_usize carried i
    let news1 ← alloc.vec.Vec.push news n
    ok (cont (iter1, news1))

/-- [yedoma::batch::{yedoma::batch::Watch}::begin]: loop 0:
    Source: 'yedoma/src/batch.rs' -/
@[rust_loop]
def _root_.yedoma.batch.Watch.begin_loop
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (items.Origin × items.New)) (news : alloc.vec.Vec items.New)
  :
  Result (alloc.vec.Vec items.New)
  := do
  loop
    (fun (iter1, news1) => batch.Watch.begin_loop.body carried iter1 news1)
    (iter, news)

/-- [yedoma::batch::{yedoma::batch::Watch}::begin]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Watch.begin
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (request : seed_engine.name.Request) (order : items.Order)
  (carried : Slice (items.Origin × items.New)) (rules : Std.U64) :
  Result (core.result.Result batch.Watch seed_engine.Abort)
  := do
  let i := Slice.len carried
  let news := alloc.vec.Vec.with_capacity items.New i
  let i1 := Slice.len carried
  let news1 ←
    batch.Watch.begin_loop { start := 0#usize, «end» := i1 } carried news
  let s := alloc.vec.Vec.deref news1
  let r ← layout.Layout.new group.profile terms request.preparers order s rules
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout1, plan) := val
    let v ← items.Order.held order carried
    let s1 := alloc.vec.Vec.deref v
    let rid ← seed_engine.name.Request.name request s1
    let v1 ← alloc.vec.Vec.clear Global layout1.lists
    let r1 ← seed_engine.relay.Relay.new plan rid
    ok (core.result.Result.Ok
      { relay := r1, layout := { layout1 with lists := v1 }, rid })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      batch.Watch (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::batch::{yedoma::batch::Watch}::new]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Watch.new
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (request : seed_engine.name.Request) (order : items.Order)
  (carried : Slice (items.Origin × items.New)) :
  Result (core.result.Result batch.Watch seed_engine.Abort)
  := do
  batch.Watch.begin group terms request order carried 0#u64

/-- [yedoma::batch::{yedoma::batch::Watch}::round]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Watch.round
  (self : batch.Watch) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × batch.Watch)
  := do
  let (r, r1) ← seed_engine.relay.Relay.round self.relay messages
  ok (r, { self with relay := r1 })

/-- [yedoma::batch::{yedoma::batch::Watch}::seen]:
    Source: 'yedoma/src/batch.rs' -/
def _root_.yedoma.batch.Watch.seen (self : batch.Watch) : Result (Option items.Seen) := do
  let b ← seed_engine.relay.Relay.ended self.relay
  if b
  then
    let whole ←
      layout.Layout.whole seed_engine.relay.Relay.Insts.YedomaSignShown
        self.layout self.relay
    let (v, index_mut_back) ← Array.index_mut_usize whole 0#usize
    let (kept, v1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Bool) v
    let whole1 := index_mut_back v1
    let (v2, index_mut_back1) ← Array.index_mut_usize whole1 1#usize
    let (fresh, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Bool) v2
    let whole2 := index_mut_back1 v3
    let (v4, _) ← Array.index_mut_usize whole2 2#usize
    let (attempts, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Bool) v4
    let a ← seed_engine.relay.Relay.digest self.relay
    ok (some { rid := self.rid, digest := a, kept, fresh, attempts })
  else ok none

end yedoma
