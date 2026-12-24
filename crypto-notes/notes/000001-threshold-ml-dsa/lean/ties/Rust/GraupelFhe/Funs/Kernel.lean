-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
import Rust.GraupelFhe.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::kernel::portable::BLOCK]
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.kernel.portable.BLOCK : Std.Usize := 64#usize

/-- [graupel_fhe::kernel::portable::reduce]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.reduce (a : Std.U32) (m : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub a m)
  core.cmp.Ord.min.trait_default core.cmp.OrdU32 a i

/-- [graupel_fhe::kernel::portable::fold]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.fold (a : Std.U64) (r : Std.U32) : Result Std.U64 := do
  let i ← lift (a &&& 4294967295#u64)
  let i1 ← a >>> 32#i32
  let i2 ← lift (UScalar.cast .U64 r)
  let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
  ok (core.num.U64.wrapping_add i i3)

/-- [graupel_fhe::kernel::portable::factor]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.factor
  (w : Std.U64) (p : Std.U64) : Result (Std.U32 × Std.U32) := do
  let i ← lift (UScalar.cast .U32 w)
  let i1 ← w <<< 32#i32
  let i2 ← i1 / p
  let i3 ← lift (UScalar.cast .U32 i2)
  ok (i, i3)

/-- [graupel_fhe::kernel::portable::shoup]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.shoup
  (a : Std.U32) (w : (Std.U32 × Std.U32)) (p : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 a)
  let (i1, i2) := w
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← i * i3
  let i5 ← i4 >>> 32#i32
  let q ← lift (UScalar.cast .U32 i5)
  let i6 ← lift (core.num.U32.wrapping_mul a i1)
  let i7 ← lift (core.num.U32.wrapping_mul q p)
  let i8 ← lift (core.num.U32.wrapping_sub i6 i7)
  kernel.portable.reduce i8 p

/-- [graupel_fhe::kernel::portable::montgomery]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.montgomery
  (x : Std.U64) (p : Std.U32) (inverse : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 x)
  let i1 ← lift (core.num.U32.wrapping_mul i inverse)
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← lift (UScalar.cast .U64 p)
  let i4 ← i2 * i3
  let high ← i4 >>> 32#i32
  let i5 ← x >>> 32#i32
  let i6 ← lift (UScalar.cast .U32 i5)
  let i7 ← lift (UScalar.cast .U32 high)
  let i8 ← lift (core.num.U32.wrapping_sub i6 i7)
  let i9 ← lift (core.num.U32.wrapping_add i8 p)
  let i10 ← 2#u32 * p
  let i11 ← kernel.portable.reduce i9 i10
  kernel.portable.reduce i11 p

/-- [graupel_fhe::kernel::portable::accumulate]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.accumulate_loop.body
  (a : Slice Std.U32) (k : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some t =>
    let i ← Array.index_usize sums t
    let i1 ← Slice.index_usize a t
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (UScalar.cast .U64 k)
    let i4 ← lift (core.num.U64.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U64.wrapping_add i i4)
    let a1 ← Array.update sums t i5
    ok (cont (iter1, a1))

/-- [graupel_fhe::kernel::portable::accumulate]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.accumulate_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 64#usize)
  (a : Slice Std.U32) (k : Std.U32) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, sums1) => kernel.portable.accumulate_loop.body a k iter1
      sums1)
    (iter, sums)

/-- [graupel_fhe::kernel::portable::accumulate]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.accumulate
  (sums : Array Std.U64 64#usize) (a : Slice Std.U32) (k : Std.U32) :
  Result (Array Std.U64 64#usize)
  := do
  let i := Slice.len a
  massert (i <= kernel.portable.BLOCK)
  let i1 := Slice.len a
  kernel.portable.accumulate_loop { start := 0#usize, «end» := i1 } sums a k

/-- [graupel_fhe::kernel::portable::fold_all]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.fold_all_loop.body
  (r : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some t =>
    let i ← Array.index_usize sums t
    let i1 ← kernel.portable.fold i r
    let a ← Array.update sums t i1
    ok (cont (iter1, a))

/-- [graupel_fhe::kernel::portable::fold_all]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.fold_all_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 64#usize)
  (r : Std.U32) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, sums1) => kernel.portable.fold_all_loop.body r iter1 sums1)
    (iter, sums)

/-- [graupel_fhe::kernel::portable::fold_all]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[reducible]
def _root_.graupel_fhe.kernel.portable.fold_all
  (sums : Array Std.U64 64#usize) (r : Std.U32) :
  Result (Array Std.U64 64#usize)
  := do
  kernel.portable.fold_all_loop
    { start := 0#usize, «end» := kernel.portable.BLOCK } sums r

/-- [graupel_fhe::kernel::portable::finish]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.finish_loop.body
  (sums : Array Std.U64 64#usize) (p : Std.U32) (inverse : Std.U32)
  (r : Std.U32) (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize sums t
    let i1 ← kernel.portable.fold i r
    let i2 ← kernel.portable.montgomery i1 p inverse
    let s ← Slice.update out t i2
    ok (cont (iter1, s))

/-- [graupel_fhe::kernel::portable::finish]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.finish_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (sums : Array Std.U64 64#usize) (p : Std.U32) (inverse : Std.U32)
  (r : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => kernel.portable.finish_loop.body sums p inverse r
      iter1 out1)
    (iter, out)

/-- [graupel_fhe::kernel::portable::finish]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.finish
  (out : Slice Std.U32) (sums : Array Std.U64 64#usize) (p : Std.U32)
  (inverse : Std.U32) (r : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  massert (i <= kernel.portable.BLOCK)
  let i1 := Slice.len out
  kernel.portable.finish_loop { start := 0#usize, «end» := i1 } out sums p
    inverse r

/-- [graupel_fhe::kernel::portable::factors]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.factors_loop.body
  (w : Slice Std.U64) (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × Std.U32))) (alloc.vec.Vec (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize w i
    let p1 ← kernel.portable.factor i1 p
    let out1 ← alloc.vec.Vec.push out p1
    ok (cont (iter1, out1))

/-- [graupel_fhe::kernel::portable::factors]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.factors_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64) (p : Std.U64)
  (out : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, out1) => kernel.portable.factors_loop.body w p iter1 out1)
    (iter, out)

/-- [graupel_fhe::kernel::portable::factors]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.factors
  (w : Slice Std.U64) (p : Std.U64) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  let i := Slice.len w
  kernel.portable.factors_loop { start := 0#usize, «end» := i } w p
    (alloc.vec.Vec.new (Std.U32 × Std.U32))

/-- [graupel_fhe::kernel::mulm]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.mulm
  (a : Std.U64) (b : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let o ← lift (U64.checked_mul a b)
  match o with
  | none =>
    let i ← lift (UScalar.cast .U128 a)
    let i1 ← lift (UScalar.cast .U128 b)
    let i2 ← i * i1
    let i3 ← lift (UScalar.cast .U128 p)
    let i4 ← i2 % i3
    ok (UScalar.cast .U64 i4)
  | some x => x % p

/-- [graupel_fhe::kernel::portable::lifted]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.lifted_loop.body
  (k : Slice Std.U64) (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize k i
    let i2 ← 1#u64 <<< 32#i32
    let i3 ← kernel.mulm i1 i2 p
    let i4 ← lift (UScalar.cast .U32 i3)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [graupel_fhe::kernel::portable::lifted]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.lifted_loop
  (iter : core.ops.range.Range Std.Usize) (k : Slice Std.U64) (p : Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => kernel.portable.lifted_loop.body k p iter1 out1)
    (iter, out)

/-- [graupel_fhe::kernel::portable::lifted]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.lifted
  (k : Slice Std.U64) (p : Std.U64) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len k
  kernel.portable.lifted_loop { start := 0#usize, «end» := i } k p
    (alloc.vec.Vec.new Std.U32)

/-- [graupel_fhe::kernel::portable::lifted_matrices]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.lifted_matrices_loop.body
  (matrices : Slice (alloc.vec.Vec Std.U64)) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some f =>
    let v ← Slice.index_usize matrices f
    let s := alloc.vec.Vec.deref v
    let v1 ← kernel.portable.lifted s p
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [graupel_fhe::kernel::portable::lifted_matrices]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.lifted_matrices_loop
  (iter : core.ops.range.Range Std.Usize)
  (matrices : Slice (alloc.vec.Vec Std.U64)) (p : Std.U64)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => kernel.portable.lifted_matrices_loop.body matrices p
      iter1 out1)
    (iter, out)

/-- [graupel_fhe::kernel::portable::lifted_matrices]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.lifted_matrices
  (matrices : Slice (alloc.vec.Vec Std.U64)) (p : Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len matrices
  kernel.portable.lifted_matrices_loop { start := 0#usize, «end» := i }
    matrices p (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [graupel_fhe::kernel::portable::forward_block]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.forward_block_loop.body
  (w : (Std.U32 × Std.U32)) (p : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U32)
  (high : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Slice Std.U32)) ((Slice Std.U32) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let u ← Slice.index_usize low j
    let i ← Slice.index_usize high j
    let z ← kernel.portable.shoup i w p
    let i1 ← lift (core.num.U32.wrapping_add u z)
    let i2 ← kernel.portable.reduce i1 p
    let s ← Slice.update low j i2
    let i3 ← lift (core.num.U32.wrapping_add u p)
    let i4 ← lift (core.num.U32.wrapping_sub i3 z)
    let i5 ← kernel.portable.reduce i4 p
    let s1 ← Slice.update high j i5
    ok (cont (iter1, s, s1))

/-- [graupel_fhe::kernel::portable::forward_block]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.forward_block_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U32)
  (high : Slice Std.U32) (w : (Std.U32 × Std.U32)) (p : Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, low1, high1) => kernel.portable.forward_block_loop.body w p
      iter1 low1 high1)
    (iter, low, high)

/-- [graupel_fhe::kernel::portable::forward_block]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.forward_block
  (low : Slice Std.U32) (high : Slice Std.U32) (w : (Std.U32 × Std.U32))
  (p : Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32))
  := do
  let i := Slice.len low
  let i1 := Slice.len high
  massert (i = i1)
  let i2 := Slice.len low
  kernel.portable.forward_block_loop { start := 0#usize, «end» := i2 } low high
    w p

/-- [graupel_fhe::kernel::portable::inverse_block]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.inverse_block_loop.body
  (w : (Std.U32 × Std.U32)) (p : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U32)
  (high : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Slice Std.U32)) ((Slice Std.U32) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let u ← Slice.index_usize low j
    let v ← Slice.index_usize high j
    let i ← lift (core.num.U32.wrapping_add u v)
    let i1 ← kernel.portable.reduce i p
    let s ← Slice.update low j i1
    let i2 ← lift (core.num.U32.wrapping_add u p)
    let i3 ← lift (core.num.U32.wrapping_sub i2 v)
    let i4 ← kernel.portable.shoup i3 w p
    let s1 ← Slice.update high j i4
    ok (cont (iter1, s, s1))

/-- [graupel_fhe::kernel::portable::inverse_block]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.inverse_block_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U32)
  (high : Slice Std.U32) (w : (Std.U32 × Std.U32)) (p : Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, low1, high1) => kernel.portable.inverse_block_loop.body w p
      iter1 low1 high1)
    (iter, low, high)

/-- [graupel_fhe::kernel::portable::inverse_block]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.inverse_block
  (low : Slice Std.U32) (high : Slice Std.U32) (w : (Std.U32 × Std.U32))
  (p : Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32))
  := do
  let i := Slice.len low
  let i1 := Slice.len high
  massert (i = i1)
  let i2 := Slice.len low
  kernel.portable.inverse_block_loop { start := 0#usize, «end» := i2 } low high
    w p

/-- [graupel_fhe::kernel::portable::scale]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.scale_loop.body
  (w : (Std.U32 × Std.U32)) (p : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← kernel.portable.shoup i1 w p
    let s ← Slice.update a i i2
    ok (cont (iter1, s))

/-- [graupel_fhe::kernel::portable::scale]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.scale_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (w : (Std.U32 × Std.U32)) (p : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => kernel.portable.scale_loop.body w p iter1 a1)
    (iter, a)

/-- [graupel_fhe::kernel::portable::scale]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.scale
  (a : Slice Std.U32) (w : (Std.U32 × Std.U32)) (p : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  kernel.portable.scale_loop { start := 0#usize, «end» := i } a w p

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::forward_layer]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.forward_layer_loop.body
  (self : kernel.portable.Portable) (half : Std.Usize) (blocks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some block =>
    let i ← 2#usize * half
    let i1 ← block * i
    let i2 ← block + 1#usize
    let i3 ← 2#usize * half
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) row
        { start := i1, «end» := i4 }
    let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut s half
    let i5 ← blocks + block
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) self.twiddles i5
    let (low1, high1) ← kernel.portable.forward_block low high p self.p
    let s1 := split_at_mut_back (low1, high1)
    let row1 := index_mut_back s1
    ok (cont (iter1, row1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::forward_layer]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.forward_layer_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (row : Slice Std.U32) (half : Std.Usize) (blocks : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => kernel.portable.Portable.forward_layer_loop.body self
      half blocks iter1 row1)
    (iter, row)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::forward_layer]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[reducible]
def _root_.graupel_fhe.kernel.portable.Portable.forward_layer
  (self : kernel.portable.Portable) (row : Slice Std.U32) (half : Std.Usize)
  (blocks : Std.Usize) :
  Result (Slice Std.U32)
  := do
  kernel.portable.Portable.forward_layer_loop
    { start := 0#usize, «end» := blocks } self row half blocks

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::inverse_layer]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.inverse_layer_loop.body
  (self : kernel.portable.Portable) (half : Std.Usize) (blocks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some block =>
    let i ← 2#usize * half
    let i1 ← block * i
    let i2 ← block + 1#usize
    let i3 ← 2#usize * half
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) row
        { start := i1, «end» := i4 }
    let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut s half
    let i5 ← blocks + block
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) self.inverse_twiddles i5
    let (low1, high1) ← kernel.portable.inverse_block low high p self.p
    let s1 := split_at_mut_back (low1, high1)
    let row1 := index_mut_back s1
    ok (cont (iter1, row1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::inverse_layer]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.inverse_layer_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (row : Slice Std.U32) (half : Std.Usize) (blocks : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => kernel.portable.Portable.inverse_layer_loop.body self
      half blocks iter1 row1)
    (iter, row)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::inverse_layer]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[reducible]
def _root_.graupel_fhe.kernel.portable.Portable.inverse_layer
  (self : kernel.portable.Portable) (row : Slice Std.U32) (half : Std.Usize)
  (blocks : Std.Usize) :
  Result (Slice Std.U32)
  := do
  kernel.portable.Portable.inverse_layer_loop
    { start := 0#usize, «end» := blocks } self row half blocks

/-- [graupel_fhe::kernel::ROW]
    Source: 'graupel/fhe/src/kernel.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.kernel.ROW : Std.Usize := 256#usize

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::forward_row]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.forward_row
  (self : kernel.portable.Portable) (row : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len row
  massert (i = kernel.ROW)
  let i1 := alloc.vec.Vec.len self.twiddles
  massert (i1 = kernel.ROW)
  let row1 ← kernel.portable.Portable.forward_layer self row 128#usize 1#usize
  let row2 ← kernel.portable.Portable.forward_layer self row1 64#usize 2#usize
  let row3 ← kernel.portable.Portable.forward_layer self row2 32#usize 4#usize
  let row4 ← kernel.portable.Portable.forward_layer self row3 16#usize 8#usize
  let row5 ← kernel.portable.Portable.forward_layer self row4 8#usize 16#usize
  let row6 ← kernel.portable.Portable.forward_layer self row5 4#usize 32#usize
  let row7 ← kernel.portable.Portable.forward_layer self row6 2#usize 64#usize
  kernel.portable.Portable.forward_layer self row7 1#usize 128#usize

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::inverse_row]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.impl.inverse_row
  (self : kernel.portable.Portable) (row : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len row
  massert (i = kernel.ROW)
  let i1 := alloc.vec.Vec.len self.inverse_twiddles
  massert (i1 = kernel.ROW)
  let row1 ← kernel.portable.Portable.inverse_layer self row 1#usize 128#usize
  let row2 ← kernel.portable.Portable.inverse_layer self row1 2#usize 64#usize
  let row3 ← kernel.portable.Portable.inverse_layer self row2 4#usize 32#usize
  let row4 ← kernel.portable.Portable.inverse_layer self row3 8#usize 16#usize
  let row5 ← kernel.portable.Portable.inverse_layer self row4 16#usize 8#usize
  let row6 ← kernel.portable.Portable.inverse_layer self row5 32#usize 4#usize
  let row7 ← kernel.portable.Portable.inverse_layer self row6 64#usize 2#usize
  kernel.portable.Portable.inverse_layer self row7 128#usize 1#usize

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::dot_block]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.dot_block_loop.body
  (self : kernel.portable.Portable) (out : Slice Std.U32)
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (terms : kernel.portable.Terms) (done1 : Std.Usize) (k : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (kernel.portable.Portable × (Array Std.U64 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some j =>
    let «at» ← terms.at + done1
    let i ← j * terms.step
    let i1 ← terms.first + i
    let z ← Slice.index_usize a i1
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i2 := Slice.len out
    let i3 ← «at» + i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := «at», «end» := i3 }
    let i4 ← Slice.index_usize k j
    let sums1 ← kernel.portable.accumulate sums s i4
    let i5 ← j % 8#usize
    if i5 = 7#usize
    then
      let sums2 ← kernel.portable.fold_all sums1 self.r
      ok (cont (iter1, sums2))
    else ok (cont (iter1, sums1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::dot_block]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.dot_block_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (out : Slice Std.U32) (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (terms : kernel.portable.Terms) (done1 : Std.Usize) (k : Slice Std.U32)
  (sums : Array Std.U64 64#usize) :
  Result (kernel.portable.Portable × (Array Std.U64 64#usize))
  := do
  loop
    (fun (iter1, sums1) => kernel.portable.Portable.dot_block_loop.body self
      out a terms done1 k iter1 sums1)
    (iter, sums)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::dot_block]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.dot_block
  (self : kernel.portable.Portable) (out : Slice Std.U32)
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (terms : kernel.portable.Terms) (done1 : Std.Usize) (k : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let sums := Array.repeat 64#usize 0#u64
  let i := Slice.len k
  let (self1, sums1) ←
    kernel.portable.Portable.dot_block_loop { start := 0#usize, «end» := i }
      self out a terms done1 k sums
  kernel.portable.finish out sums1 self1.p self1.inverse self1.r

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::dot_terms]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.dot_terms_loop.body
  (self : kernel.portable.Portable)
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (terms : kernel.portable.Terms) (k : Slice Std.U32) (out : Slice Std.U32)
  (done1 : Std.Usize) :
  Result (ControlFlow ((Slice Std.U32) × Std.Usize) (Slice Std.U32))
  := do
  let i := Slice.len out
  if done1 < i
  then
    let i1 := Slice.len out
    let i2 ← i1 - done1
    let i3 ←
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize kernel.portable.BLOCK i2
    let «end» ← done1 + i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := done1, «end» }
    let s1 ← kernel.portable.Portable.dot_block self s a terms done1 k
    let out1 := index_mut_back s1
    ok (cont (out1, «end»))
  else ok (done out)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::dot_terms]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.dot_terms_loop
  (self : kernel.portable.Portable) (out : Slice Std.U32)
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (terms : kernel.portable.Terms) (k : Slice Std.U32) (done1 : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (out1, done2) => kernel.portable.Portable.dot_terms_loop.body self a
      terms k out1 done2)
    (out, done1)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::dot_terms]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[reducible]
def _root_.graupel_fhe.kernel.portable.Portable.dot_terms
  (self : kernel.portable.Portable) (out : Slice Std.U32)
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (terms : kernel.portable.Terms) (k : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  kernel.portable.Portable.dot_terms_loop self out a terms k 0#usize

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::axis]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.axis_loop0.body
  (a : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (copy : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done copy)
  | some row =>
    let i ← row * kernel.ROW
    let i1 ← row + 1#usize
    let i2 ← i1 * kernel.ROW
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) a { start := i, «end» := i2 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let copy1 ← alloc.vec.Vec.push copy z
    ok (cont (iter1, copy1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::axis]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.axis_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (copy : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, copy1) => kernel.portable.Portable.axis_loop0.body a iter1
      copy1)
    (iter, copy)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::axis]: loop body 1:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.axis_loop1.body
  (self : kernel.portable.Portable) (stride : Std.Usize) (d : Std.Usize)
  (matrix : Slice Std.U32)
  (copy : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some row =>
    let i ← row / stride
    let j ← i % d
    let i1 ← j * stride
    let i2 ← row - i1
    let i3 ← row * kernel.ROW
    let i4 ← row + 1#usize
    let i5 ← i4 * kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) a
        { start := i3, «end» := i5 }
    let s1 := alloc.vec.Vec.deref copy
    let i6 ← j * d
    let i7 ← j + 1#usize
    let i8 ← i7 * d
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) matrix { start := i6, «end» := i8 }
    let s3 ←
      kernel.portable.Portable.dot_terms self s s1
        { first := i2, step := stride, «at» := 0#usize } s2
    let a1 := index_mut_back s3
    ok (cont (iter1, a1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::axis]: loop 1:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.axis_loop1
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (a : Slice Std.U32) (stride : Std.Usize) (d : Std.Usize)
  (matrix : Slice Std.U32)
  (copy : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => kernel.portable.Portable.axis_loop1.body self stride d
      matrix copy iter1 a1)
    (iter, a)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::axis]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.axis
  (self : kernel.portable.Portable) (a : Slice Std.U32) (stride : Std.Usize)
  (d : Std.Usize) (matrix : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let i1 ← i / kernel.ROW
  let copy ←
    kernel.portable.Portable.axis_loop0 { start := 0#usize, «end» := i1 } a
      (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  let i2 := Slice.len a
  let i3 ← i2 / kernel.ROW
  kernel.portable.Portable.axis_loop1 { start := 0#usize, «end» := i3 } self a
    stride d matrix copy

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::odd_part]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.odd_part_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (i3 : Std.U64) (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v2 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (matrices : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (stride : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.Usize) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some f =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v f
    let d ← i4 - 1#usize
    let stride1 ← stride / d
    let v5 ← Slice.index_usize matrices f
    let s := alloc.vec.Vec.deref v5
    let a1 ←
      kernel.portable.Portable.axis
        {
          odd := v,
          p := i,
          inverse := i1,
          r := i2,
          inverse_row := i3,
          twiddles := v1,
          inverse_twiddles := v2,
          matrices := v3,
          inverse_matrices := v4
        } a stride1 d s
    ok (cont (iter1, a1, stride1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::odd_part]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.odd_part_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (i3 : Std.U64)
  (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v2 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (a : Slice Std.U32)
  (matrices : Slice (alloc.vec.Vec Std.U32)) (stride : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1, stride1) => kernel.portable.Portable.odd_part_loop.body v
      i i1 i2 i3 v1 v2 v3 v4 matrices iter1 a1 stride1)
    (iter, a, stride)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::odd_part]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.odd_part
  (self : kernel.portable.Portable) (a : Slice Std.U32)
  (matrices : Slice (alloc.vec.Vec Std.U32)) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let stride ← i / kernel.ROW
  let i1 := alloc.vec.Vec.len self.odd
  kernel.portable.Portable.odd_part_loop { start := 0#usize, «end» := i1 }
    self.odd self.p self.inverse self.r self.inverse_row self.twiddles
    self.inverse_twiddles self.matrices self.inverse_matrices a matrices stride

/-- [graupel_fhe::kernel::inverse_word]: loop body 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.inverse_word_loop.body
  (p : Std.U32) (iter : core.ops.range.Range Std.Usize) (x : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some _ =>
    let i ← lift (core.num.U32.wrapping_mul p x)
    let i1 ← lift (core.num.U32.wrapping_sub 2#u32 i)
    let x1 ← lift (core.num.U32.wrapping_mul x i1)
    ok (cont (iter1, x1))

/-- [graupel_fhe::kernel::inverse_word]: loop 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.inverse_word_loop
  (iter : core.ops.range.Range Std.Usize) (p : Std.U32) (x : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, x1) => kernel.inverse_word_loop.body p iter1 x1)
    (iter, x)

/-- [graupel_fhe::kernel::inverse_word]:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[reducible]
def _root_.graupel_fhe.kernel.inverse_word (p : Std.U32) : Result Std.U32 := do
  kernel.inverse_word_loop { start := 0#usize, «end» := 5#usize } p p

/-- [graupel_fhe::kernel::powm]: loop body 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.powm_loop.body
  (p : Std.U64) (a : Std.U64) (e : Std.U64) (power : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64 × Std.U64) Std.U64)
  := do
  if e > 0#u64
  then
    let i ← lift (e &&& 1#u64)
    let power1 ← if i = 1#u64
                 then kernel.mulm power a p
                 else ok power
    let a1 ← kernel.mulm a a p
    let e1 ← e >>> 1#i32
    ok (cont (a1, e1, power1))
  else ok (done power)

/-- [graupel_fhe::kernel::powm]: loop 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.powm_loop
  (a : Std.U64) (e : Std.U64) (p : Std.U64) (power : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (a1, e1, power1) => kernel.powm_loop.body p a1 e1 power1)
    (a, e, power)

/-- [graupel_fhe::kernel::powm]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.powm
  (a : Std.U64) (e : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let a1 ← a % p
  kernel.powm_loop a1 e p 1#u64

/-- [graupel_fhe::kernel::power_of_generator]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.power_of_generator
  (r : Std.Usize) (e : Std.Usize) : Result Std.Usize := do
  let i ← if r = 7#usize
          then ok 3#u64
          else ok 2#u64
  let i1 ← lift (UScalar.cast .U64 e)
  let i2 ← lift (UScalar.cast .U64 r)
  let i3 ← kernel.powm i i1 i2
  ok (UScalar.cast .Usize i3)

/-- [graupel_fhe::kernel::invm]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.invm (a : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let i ← p - 2#u64
  kernel.powm a i p

/-- [graupel_fhe::kernel::inverse_matrix]: loop body 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.inverse_matrix_loop.body
  (r : Std.Usize) (w : Std.U64) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (matrix : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrix)
  | some k =>
    let i ← r - 1#usize
    let i1 ← k / i
    let i2 ← r - 1#usize
    let i3 ← k % i2
    let i4 ← i1 + i3
    let e ← kernel.power_of_generator r i4
    let i5 ← r - e
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← kernel.powm w i6 p
    let i8 ← i7 + p
    let i9 ← i8 - 1#u64
    let i10 ← i9 % p
    let i11 ← lift (UScalar.cast .U64 r)
    let i12 ← kernel.invm i11 p
    let i13 ← kernel.mulm i10 i12 p
    let matrix1 ← alloc.vec.Vec.push matrix i13
    ok (cont (iter1, matrix1))

/-- [graupel_fhe::kernel::inverse_matrix]: loop 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.inverse_matrix_loop
  (iter : core.ops.range.Range Std.Usize) (r : Std.Usize) (w : Std.U64)
  (p : Std.U64) (matrix : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, matrix1) => kernel.inverse_matrix_loop.body r w p iter1
      matrix1)
    (iter, matrix)

/-- [graupel_fhe::kernel::inverse_matrix]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.inverse_matrix
  (r : Std.Usize) (w : Std.U64) (p : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← r - 1#usize
  let i1 ← r - 1#usize
  let i2 ← i * i1
  kernel.inverse_matrix_loop { start := 0#usize, «end» := i2 } r w p
    (alloc.vec.Vec.new Std.U64)

/-- [graupel_fhe::kernel::forward_matrix]: loop body 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.forward_matrix_loop.body
  (r : Std.Usize) (w : Std.U64) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (matrix : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrix)
  | some k =>
    let i ← r - 1#usize
    let i1 ← k / i
    let i2 ← r - 1#usize
    let i3 ← k % i2
    let i4 ← i1 + i3
    let i5 ← kernel.power_of_generator r i4
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← kernel.powm w i6 p
    let matrix1 ← alloc.vec.Vec.push matrix i7
    ok (cont (iter1, matrix1))

/-- [graupel_fhe::kernel::forward_matrix]: loop 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.forward_matrix_loop
  (iter : core.ops.range.Range Std.Usize) (r : Std.Usize) (w : Std.U64)
  (p : Std.U64) (matrix : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, matrix1) => kernel.forward_matrix_loop.body r w p iter1
      matrix1)
    (iter, matrix)

/-- [graupel_fhe::kernel::forward_matrix]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.forward_matrix
  (r : Std.Usize) (w : Std.U64) (p : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← r - 1#usize
  let i1 ← r - 1#usize
  let i2 ← i * i1
  kernel.forward_matrix_loop { start := 0#usize, «end» := i2 } r w p
    (alloc.vec.Vec.new Std.U64)

/-- [graupel_fhe::kernel::primitive]: loop body 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.primitive_loop.body
  (w : Std.U64) (odd : Slice Std.Usize) (m : Std.U64) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some f =>
    let i ← Slice.index_usize odd f
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← m / i1
    let i3 ← kernel.powm w i2 p
    ok (cont (iter1, all && (i3 != 1#u64)))

/-- [graupel_fhe::kernel::primitive]: loop 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.primitive_loop
  (iter : core.ops.range.Range Std.Usize) (w : Std.U64) (odd : Slice Std.Usize)
  (m : Std.U64) (p : Std.U64) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => kernel.primitive_loop.body w odd m p iter1 all1)
    (iter, all)

/-- [graupel_fhe::kernel::primitive]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.primitive
  (w : Std.U64) (odd : Slice Std.Usize) (m : Std.U64) (p : Std.U64) :
  Result Bool
  := do
  let i ← m / 2#u64
  let i1 ← kernel.powm w i p
  let i2 := Slice.len odd
  kernel.primitive_loop { start := 0#usize, «end» := i2 } w odd m p (i1 !=
    1#u64)

/-- [graupel_fhe::kernel::first_root]: loop body 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.first_root_loop.body
  (odd : Slice Std.Usize) (m : Std.U64) (p : Std.U64) (g : Std.U64) :
  Result (ControlFlow Std.U64 Std.U64)
  := do
  let i ← p - 1#u64
  let i1 ← i / m
  let i2 ← kernel.powm g i1 p
  let b ← kernel.primitive i2 odd m p
  if b
  then ok (done g)
  else let g1 ← g + 1#u64
       ok (cont g1)

/-- [graupel_fhe::kernel::first_root]: loop 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.first_root_loop
  (odd : Slice Std.Usize) (m : Std.U64) (p : Std.U64) (g : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun g1 => kernel.first_root_loop.body odd m p g1)
    g

/-- [graupel_fhe::kernel::first_root]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.first_root
  (odd : Slice Std.Usize) (m : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let g ← kernel.first_root_loop odd m p 2#u64
  let i ← p - 1#u64
  let i1 ← i / m
  kernel.powm g i1 p

/-- [graupel_fhe::kernel::exponent]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.exponent (i : Std.Usize) : Result Std.Usize := do
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← core.num.U8.reverse_bits i1
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← 2#usize * i3
  i4 + 1#usize

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Tables}::new]: loop body 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.Tables.new_loop0.body
  (odd : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize) (m : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some f =>
    let i ← Slice.index_usize odd f
    let i1 ← lift (UScalar.cast .U64 i)
    let m1 ← m * i1
    ok (cont (iter1, m1))

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Tables}::new]: loop 0:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.Tables.new_loop0
  (iter : core.ops.range.Range Std.Usize) (odd : Slice Std.Usize) (m : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, m1) => kernel.Tables.new_loop0.body odd iter1 m1)
    (iter, m)

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Tables}::new]: loop body 1:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.Tables.new_loop1.body
  (p : Std.U64) (psi : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (twiddles : alloc.vec.Vec Std.U64) (inverse_twiddles : alloc.vec.Vec Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (twiddles, inverse_twiddles))
  | some i =>
    let i1 ← kernel.exponent i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 / 2#u64
    let w ← kernel.powm psi i3 p
    let twiddles1 ← alloc.vec.Vec.push twiddles w
    let i4 ← kernel.invm w p
    let inverse_twiddles1 ← alloc.vec.Vec.push inverse_twiddles i4
    ok (cont (iter1, twiddles1, inverse_twiddles1))

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Tables}::new]: loop 1:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.Tables.new_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Std.U64) (psi : Std.U64)
  (twiddles : alloc.vec.Vec Std.U64) (inverse_twiddles : alloc.vec.Vec Std.U64)
  :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, twiddles1, inverse_twiddles1) => kernel.Tables.new_loop1.body
      p psi iter1 twiddles1 inverse_twiddles1)
    (iter, twiddles, inverse_twiddles)

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Tables}::new]: loop body 2:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.Tables.new_loop2.body
  (odd : Slice Std.Usize) (p : Std.U64) (m : Std.U64) (root : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (omega : alloc.vec.Vec Std.U64)
  (forward : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (inverse : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (omega, forward, inverse))
  | some f =>
    let i ← Slice.index_usize odd f
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← m / i1
    let w ← kernel.powm root i2 p
    let omega1 ← alloc.vec.Vec.push omega w
    let i3 ← Slice.index_usize odd f
    let v ← kernel.forward_matrix i3 w p
    let forward1 ← alloc.vec.Vec.push forward v
    let i4 ← Slice.index_usize odd f
    let v1 ← kernel.inverse_matrix i4 w p
    let inverse1 ← alloc.vec.Vec.push inverse v1
    ok (cont (iter1, omega1, forward1, inverse1))

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Tables}::new]: loop 2:
    Source: 'graupel/fhe/src/kernel.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.Tables.new_loop2
  (iter : core.ops.range.Range Std.Usize) (odd : Slice Std.Usize) (p : Std.U64)
  (m : Std.U64) (root : Std.U64) (omega : alloc.vec.Vec Std.U64)
  (forward : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (inverse : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, omega1, forward1, inverse1) => kernel.Tables.new_loop2.body
      odd p m root iter1 omega1 forward1 inverse1)
    (iter, omega, forward, inverse)

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Tables}::new]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Tables.new
  (odd : Slice Std.Usize) (p : Std.U64) : Result kernel.Tables := do
  let i := Slice.len odd
  let m ← kernel.Tables.new_loop0 { start := 0#usize, «end» := i } odd 512#u64
  let i1 ← p % m
  massert (i1 = 1#u64)
  let root ← kernel.first_root odd m p
  let i2 ← m / 512#u64
  let psi ← kernel.powm root i2 p
  let (twiddles, inverse_twiddles) ←
    kernel.Tables.new_loop1 { start := 0#usize, «end» := kernel.ROW } p psi
      (alloc.vec.Vec.new Std.U64) (alloc.vec.Vec.new Std.U64)
  let i3 := Slice.len odd
  let (omega, forward, inverse) ←
    kernel.Tables.new_loop2 { start := 0#usize, «end» := i3 } odd p m root
      (alloc.vec.Vec.new Std.U64) (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  let i4 ← lift (UScalar.cast .U64 kernel.ROW)
  let i5 ← kernel.invm i4 p
  ok
    {
      psi,
      omega,
      twiddles,
      inverse_twiddles,
      forward,
      inverse,
      inverse_row := i5
    }

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::new]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.new
  (odd : Slice Std.Usize) (p : Std.U64) : Result kernel.portable.Portable := do
  let t ← kernel.Tables.new odd p
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize odd
  let i ← lift (UScalar.cast .U32 p)
  let i1 ← lift (UScalar.cast .U32 p)
  let i2 ← kernel.inverse_word i1
  let i3 ← 1#u64 <<< 32#i32
  let i4 ← i3 % p
  let i5 ← lift (UScalar.cast .U32 i4)
  let s := alloc.vec.Vec.deref t.twiddles
  let v1 ← kernel.portable.factors s p
  let s1 := alloc.vec.Vec.deref t.inverse_twiddles
  let v2 ← kernel.portable.factors s1 p
  let s2 := alloc.vec.Vec.deref t.forward
  let v3 ← kernel.portable.lifted_matrices s2 p
  let s3 := alloc.vec.Vec.deref t.inverse
  let v4 ← kernel.portable.lifted_matrices s3 p
  ok
    {
      odd := v,
      p := i,
      inverse := i2,
      r := i5,
      inverse_row := t.inverse_row,
      twiddles := v1,
      inverse_twiddles := v2,
      matrices := v3,
      inverse_matrices := v4
    }

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::p]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.impl.p
  (self : kernel.portable.Portable) : Result Std.U64 := do
  ok (UScalar.cast .U64 self.p)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::r]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.impl.r
  (self : kernel.portable.Portable) : Result Std.U64 := do
  ok (UScalar.cast .U64 self.r)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::ntt]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.ntt_loop.body
  (self : kernel.portable.Portable) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some row =>
    let i ← row * kernel.ROW
    let i1 ← row + 1#usize
    let i2 ← i1 * kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) a
        { start := i, «end» := i2 }
    let s1 ← kernel.portable.Portable.forward_row self s
    let a1 := index_mut_back s1
    ok (cont (iter1, a1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::ntt]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.ntt_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (a : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => kernel.portable.Portable.ntt_loop.body self iter1 a1)
    (iter, a)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::ntt]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.ntt
  (self : kernel.portable.Portable) (a : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let i1 ← i / kernel.ROW
  let a1 ←
    kernel.portable.Portable.ntt_loop { start := 0#usize, «end» := i1 } self a
  let s := alloc.vec.Vec.deref self.matrices
  kernel.portable.Portable.odd_part self a1 s

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::smul]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.smul
  (self : kernel.portable.Portable) (a : Slice Std.U32) (k : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i ← kernel.portable.Portable.impl.p self
  let i1 ← k % i
  let i2 ← kernel.portable.Portable.impl.p self
  let p ← kernel.portable.factor i1 i2
  kernel.portable.scale a p self.p

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::intt]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.intt_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (i3 : Std.U64) (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v2 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some row =>
    let i4 ← row * kernel.ROW
    let i5 ← row + 1#usize
    let i6 ← i5 * kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) a
        { start := i4, «end» := i6 }
    let s1 ←
      kernel.portable.Portable.impl.inverse_row
        {
          odd := v,
          p := i,
          inverse := i1,
          r := i2,
          inverse_row := i3,
          twiddles := v1,
          inverse_twiddles := v2,
          matrices := v3,
          inverse_matrices := v4
        } s
    let a1 := index_mut_back s1
    ok (cont (iter1, a1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::intt]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.intt_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (i3 : Std.U64)
  (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v2 : alloc.vec.Vec (Std.U32 × Std.U32))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (a : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => kernel.portable.Portable.intt_loop.body v i i1 i2 i3 v1
      v2 v3 v4 iter1 a1)
    (iter, a)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::intt]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.intt
  (self : kernel.portable.Portable) (a : Slice Std.U32) (k : Std.U64) :
  Result (Slice Std.U32)
  := do
  let s := alloc.vec.Vec.deref self.inverse_matrices
  let a1 ← kernel.portable.Portable.odd_part self a s
  let i := Slice.len a1
  let i1 ← i / kernel.ROW
  let a2 ←
    kernel.portable.Portable.intt_loop { start := 0#usize, «end» := i1 }
      self.odd self.p self.inverse self.r self.inverse_row self.twiddles
      self.inverse_twiddles self.matrices self.inverse_matrices a1
  let i2 ← kernel.portable.Portable.impl.p self
  let i3 ← k % i2
  let i4 ← kernel.portable.Portable.impl.p self
  let i5 ← kernel.mulm i3 self.inverse_row i4
  kernel.portable.Portable.smul self a2 i5

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::mul]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.mul_loop.body
  (self : kernel.portable.Portable) (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Slice.index_usize b i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i2 * i4
    let i6 ← kernel.portable.montgomery i5 self.p self.inverse
    let s ← Slice.update out i i6
    ok (cont (iter1, s))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::mul]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.mul_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (out : Slice Std.U32) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => kernel.portable.Portable.mul_loop.body self a b iter1
      out1)
    (iter, out)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::mul]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.mul
  (self : kernel.portable.Portable) (out : Slice Std.U32) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let i1 := Slice.len out
  massert (i >= i1)
  let i2 := Slice.len b
  let i3 := Slice.len out
  massert (i2 >= i3)
  let i4 := Slice.len out
  kernel.portable.Portable.mul_loop { start := 0#usize, «end» := i4 } self out
    a b

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::mac]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.mac_loop.body
  (self : kernel.portable.Portable) (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Slice.index_usize b i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i2 * i4
    let term ← kernel.portable.montgomery i5 self.p self.inverse
    let i6 ← Slice.index_usize out i
    let i7 ← lift (core.num.U32.wrapping_add i6 term)
    let i8 ← kernel.portable.reduce i7 self.p
    let s ← Slice.update out i i8
    ok (cont (iter1, s))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::mac]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.mac_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (out : Slice Std.U32) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => kernel.portable.Portable.mac_loop.body self a b iter1
      out1)
    (iter, out)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::mac]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.mac
  (self : kernel.portable.Portable) (out : Slice Std.U32) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let i1 := Slice.len out
  massert (i >= i1)
  let i2 := Slice.len b
  let i3 := Slice.len out
  massert (i2 >= i3)
  let i4 := Slice.len out
  kernel.portable.Portable.mac_loop { start := 0#usize, «end» := i4 } self out
    a b

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::strided_block]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.strided_block_loop.body
  (self : kernel.portable.Portable) (out : Slice Std.U32) (a : Slice Std.U32)
  (stride : Std.Usize) (done1 : Std.Usize) (k : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (kernel.portable.Portable × (Array Std.U64 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some j =>
    let i ← j * stride
    let «at» ← i + done1
    let i1 := Slice.len out
    let i2 ← «at» + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) a { start := «at», «end» := i2 }
    let i3 ← Slice.index_usize k j
    let sums1 ← kernel.portable.accumulate sums s i3
    let i4 ← j % 8#usize
    if i4 = 7#usize
    then
      let sums2 ← kernel.portable.fold_all sums1 self.r
      ok (cont (iter1, sums2))
    else ok (cont (iter1, sums1))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::strided_block]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.strided_block_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (out : Slice Std.U32) (a : Slice Std.U32) (stride : Std.Usize)
  (done1 : Std.Usize) (k : Slice Std.U32) (sums : Array Std.U64 64#usize) :
  Result (kernel.portable.Portable × (Array Std.U64 64#usize))
  := do
  loop
    (fun (iter1, sums1) => kernel.portable.Portable.strided_block_loop.body
      self out a stride done1 k iter1 sums1)
    (iter, sums)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::strided_block]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.strided_block
  (self : kernel.portable.Portable) (out : Slice Std.U32) (a : Slice Std.U32)
  (stride : Std.Usize) (done1 : Std.Usize) (k : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let sums := Array.repeat 64#usize 0#u64
  let i := Slice.len k
  let (self1, sums1) ←
    kernel.portable.Portable.strided_block_loop
      { start := 0#usize, «end» := i } self out a stride done1 k sums
  kernel.portable.finish out sums1 self1.p self1.inverse self1.r

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::lincomb_strided]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.lincomb_strided_loop.body
  (self : kernel.portable.Portable) (a : Slice Std.U32) (stride : Std.Usize)
  (k : alloc.vec.Vec Std.U32) (out : Slice Std.U32) (done1 : Std.Usize) :
  Result (ControlFlow ((Slice Std.U32) × Std.Usize) (Slice Std.U32))
  := do
  let i := Slice.len out
  if done1 < i
  then
    let i1 := Slice.len out
    let i2 ← i1 - done1
    let i3 ←
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize kernel.portable.BLOCK i2
    let «end» ← done1 + i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := done1, «end» }
    let s1 := alloc.vec.Vec.deref k
    let s2 ← kernel.portable.Portable.strided_block self s a stride done1 s1
    let out1 := index_mut_back s2
    ok (cont (out1, «end»))
  else ok (done out)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::lincomb_strided]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.lincomb_strided_loop
  (self : kernel.portable.Portable) (out : Slice Std.U32) (a : Slice Std.U32)
  (stride : Std.Usize) (k : alloc.vec.Vec Std.U32) (done1 : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (out1, done2) => kernel.portable.Portable.lincomb_strided_loop.body
      self a stride k out1 done2)
    (out, done1)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::lincomb_strided]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.lincomb_strided
  (self : kernel.portable.Portable) (out : Slice Std.U32) (a : Slice Std.U32)
  (stride : Std.Usize) (k : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  let i ← kernel.portable.Portable.impl.p self
  let k1 ← kernel.portable.lifted k i
  kernel.portable.Portable.lincomb_strided_loop self out a stride k1 0#usize

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::lincomb_at]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.lincomb_at
  (self : kernel.portable.Portable) (out : Slice Std.U32)
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) («at» : Std.Usize)
  (k : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len k
  let i1 := Slice.len a
  massert (i = i1)
  let i2 := Slice.len a
  massert (i2 <= 128#usize)
  let i3 ← kernel.portable.Portable.impl.p self
  let v ← kernel.portable.lifted k i3
  let s := alloc.vec.Vec.deref v
  kernel.portable.Portable.dot_terms self out a
    { first := 0#usize, step := 1#usize, «at» } s

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::add]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.add_loop.body
  (self : kernel.portable.Portable) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (core.num.U32.wrapping_add i1 i2)
    let i4 ← kernel.portable.reduce i3 self.p
    let s ← Slice.update a i i4
    ok (cont (iter1, s))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::add]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => kernel.portable.Portable.add_loop.body self b iter1 a1)
    (iter, a)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::add]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.add
  (self : kernel.portable.Portable) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len b
  let i1 := Slice.len a
  massert (i >= i1)
  let i2 := Slice.len a
  kernel.portable.Portable.add_loop { start := 0#usize, «end» := i2 } self a b

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::sub]: loop body 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.kernel.portable.Portable.sub_loop.body
  (self : kernel.portable.Portable) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (core.num.U32.wrapping_add i1 self.p)
    let i3 ← Slice.index_usize b i
    let i4 ← lift (core.num.U32.wrapping_sub i2 i3)
    let i5 ← kernel.portable.reduce i4 self.p
    let s ← Slice.update a i i5
    ok (cont (iter1, s))

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::sub]: loop 0:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
@[rust_loop]
def _root_.graupel_fhe.kernel.portable.Portable.sub_loop
  (iter : core.ops.range.Range Std.Usize) (self : kernel.portable.Portable)
  (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => kernel.portable.Portable.sub_loop.body self b iter1 a1)
    (iter, a)

/-- [graupel_fhe::kernel::portable::{graupel_fhe::kernel::portable::Portable}::sub]:
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
def _root_.graupel_fhe.kernel.portable.Portable.sub
  (self : kernel.portable.Portable) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len b
  let i1 := Slice.len a
  massert (i >= i1)
  let i2 := Slice.len a
  kernel.portable.Portable.sub_loop { start := 0#usize, «end» := i2 } self a b

/-- [graupel_fhe::kernel::entry]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.entry (exponent : Std.Usize) : Result Std.Usize := do
  let i ← exponent % 512#usize
  let i1 ← i / 2#usize
  let i2 ← lift (UScalar.cast .U8 i1)
  let i3 ← core.num.U8.reverse_bits i2
  ok (UScalar.cast .Usize i3)

/-- [graupel_fhe::kernel::suits]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.suits (length : Std.Usize) : Result Bool := do
  let i ← lift (length &&& 31#usize)
  ok (i = 0#usize)

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::ntt]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.ntt
  (self : kernel.Kernel) (a : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len a
  let b ← kernel.suits i
  massert b
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.ntt kernel1 a

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::smul]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.smul
  (self : kernel.Kernel) (a : Slice Std.U32) (k : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let b ← kernel.suits i
  massert b
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.smul kernel1 a k

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::add]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.add
  (self : kernel.Kernel) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let b1 ← kernel.suits i
  massert b1
  let i1 := Slice.len b
  let i2 := Slice.len a
  massert (i1 >= i2)
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.add kernel1 a b

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::mul]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.mul
  (self : kernel.Kernel) (out : Slice Std.U32) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  let b1 ← kernel.suits i
  massert b1
  let i1 := Slice.len a
  let i2 := Slice.len out
  massert (i1 >= i2)
  let i3 := Slice.len b
  let i4 := Slice.len out
  massert (i3 >= i4)
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.mul kernel1 out a b

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::lincomb_strided]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.lincomb_strided
  (self : kernel.Kernel) (out : Slice Std.U32) (a : Slice Std.U32)
  (stride : Std.Usize) (k : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  let b ← kernel.suits i
  massert b
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.lincomb_strided kernel1 out a stride k

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::intt]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.intt
  (self : kernel.Kernel) (a : Slice Std.U32) (k : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let b ← kernel.suits i
  massert b
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.intt kernel1 a k

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::sub]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.sub
  (self : kernel.Kernel) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let b1 ← kernel.suits i
  massert b1
  let i1 := Slice.len b
  let i2 := Slice.len a
  massert (i1 >= i2)
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.sub kernel1 a b

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::mac]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.mac
  (self : kernel.Kernel) (out : Slice Std.U32) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  let b1 ← kernel.suits i
  massert b1
  let i1 := Slice.len a
  let i2 := Slice.len out
  massert (i1 >= i2)
  let i3 := Slice.len b
  let i4 := Slice.len out
  massert (i3 >= i4)
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.mac kernel1 out a b

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::new]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.new
  (odd : Slice Std.Usize) (p : Std.U64) : Result kernel.Kernel := do
  let p1 ← kernel.portable.Portable.new odd p
  ok (kernel.Kernel.Portable p1)

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::pick]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.pick
  (portable : Bool) (odd : Slice Std.Usize) (p : Std.U64) :
  Result kernel.Kernel
  := do
  if portable
  then
    let p1 ← kernel.portable.Portable.new odd p
    ok (kernel.Kernel.Portable p1)
  else kernel.Kernel.new odd p

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::p]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.p (self : kernel.Kernel) : Result Std.U64 := do
  let ⟨ kernel1 ⟩ := self
  kernel.portable.Portable.impl.p kernel1

/-- [graupel_fhe::kernel::{graupel_fhe::kernel::Kernel}::r]:
    Source: 'graupel/fhe/src/kernel.rs' -/
def _root_.graupel_fhe.kernel.Kernel.r (self : kernel.Kernel) : Result Std.U64 := do
  let i ← 1#u64 <<< 32#i32
  let i1 ← kernel.Kernel.p self
  i % i1

end graupel_fhe
