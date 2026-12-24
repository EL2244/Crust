-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::maps::SETS]
    Source: 'moulin/mpc/src/maps.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.maps.SETS : Result Std.Usize := do
  let i ← moulin_core.dist.TOP_BITS
  1#usize <<< i

/-- [moulin_mpc::maps::one_hot_transposed]: loop body 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.one_hot_transposed_loop0_loop0.body
  (bit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some set =>
    let i ← lift (set &&& bit)
    if i = 0#usize
    then
      let i1 ← lift (set ||| bit)
      let f ← Slice.index_usize x i1
      let f1 ← Slice.index_usize x set
      let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let i2 ← lift (set ||| bit)
      let s ← Slice.update x i2 f2
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [moulin_mpc::maps::one_hot_transposed]: loop 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.one_hot_transposed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (bit : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => maps.one_hot_transposed_loop0_loop0.body bit iter1 x1)
    (iter, x)

/-- [moulin_mpc::maps::one_hot_transposed]: loop body 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.one_hot_transposed_loop0.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let bit ← 1#usize <<< i
    let i1 ← maps.SETS
    let x1 ←
      maps.one_hot_transposed_loop0_loop0 { start := 0#usize, «end» := i1 } x
        bit
    ok (cont (iter1, x1))

/-- [moulin_mpc::maps::one_hot_transposed]: loop 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.one_hot_transposed_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => maps.one_hot_transposed_loop0.body iter1 x1)
    (iter, x)

/-- [moulin_mpc::maps::one_hot_transposed]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.one_hot_transposed
  (x : Slice moulin_core.field.Fp) : Result (Slice moulin_core.field.Fp) := do
  let i := Slice.len x
  let i1 ← maps.SETS
  massert (i = i1)
  let i2 ← moulin_core.dist.TOP_BITS
  maps.one_hot_transposed_loop0 { start := 0#usize, «end» := i2 } x

/-- [moulin_mpc::maps::add_run]: loop body 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.add_run_loop.body
  (sign : Std.I64) (run : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize run i
    let i3 ← lift (core.num.I64.wrapping_mul sign i2)
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let s ← Slice.update sums i i4
    ok (cont (iter1, s))

/-- [moulin_mpc::maps::add_run]: loop 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.add_run_loop
  (iter : core.ops.range.Range Std.Usize) (sign : Std.I64)
  (sums : Slice Std.I64) (run : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => maps.add_run_loop.body sign run iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::maps::add_run]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.add_run
  (out : Slice Std.I64) (a : Std.Usize) (sign : Std.I64) (x : Slice Std.I64)
  (b : Std.Usize) :
  Result (Slice Std.I64)
  := do
  let i ← moulin_core.hadamard.SYLVESTER * a
  let i1 ← a + 1#usize
  let i2 ← moulin_core.hadamard.SYLVESTER * i1
  let (sums, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) out
      { start := i, «end» := i2 }
  let i3 ← moulin_core.hadamard.SYLVESTER * b
  let i4 ← b + 1#usize
  let i5 ← moulin_core.hadamard.SYLVESTER * i4
  let run ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) x { start := i3, «end» := i5 }
  let sums1 ←
    maps.add_run_loop
      { start := 0#usize, «end» := moulin_core.hadamard.SYLVESTER } sign sums
      run
  ok (index_mut_back sums1)

/-- [moulin_mpc::maps::LIFT]
    Source: 'moulin/mpc/src/maps.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.maps.LIFT : Result Std.I64 := do
  let i ← moulin_core.field.P
  let i1 ← i <<< 15#i32
  ok (UScalar.hcast .I64 i1)

/-- [moulin_mpc::maps::hadamard]: loop body 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.hadamard_loop0.body
  (x : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (held : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    let f ← Slice.index_usize x i
    let i1 ← moulin_core.field.Fp.centred f
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) held
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i
    let v1 := index_mut_back i1
    let held1 := deref_mut_back v1
    ok (cont (iter1, held1))

/-- [moulin_mpc::maps::hadamard]: loop 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.hadamard_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (held : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, held1) => maps.hadamard_loop0.body x iter1 held1)
    (iter, held)

/-- [moulin_mpc::maps::hadamard]: loop body 2:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.hadamard_loop1_loop0.body
  (held : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (transposed : Bool)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) (Bool ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (transposed, out))
  | some b =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    if transposed
    then
      let a1 ← moulin_core.hadamard.PAL
      let a2 ← Array.index_usize a1 b
      let i ← Array.index_usize a2 a
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) held
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← maps.add_run s a i s1 b
      let v2 := deref_mut_back1 s2
      let out1 := deref_mut_back v2
      ok (cont (iter1, true, out1))
    else
      let a1 ← moulin_core.hadamard.PAL
      let a2 ← Array.index_usize a1 a
      let i ← Array.index_usize a2 b
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) held
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← maps.add_run s a i s1 b
      let v2 := deref_mut_back1 s2
      let out1 := deref_mut_back v2
      ok (cont (iter1, false, out1))

/-- [moulin_mpc::maps::hadamard]: loop 2:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.hadamard_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (transposed : Bool)
  (held : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (a : Std.Usize) :
  Result (Bool × (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  loop
    (fun (iter1, transposed1, out1) => maps.hadamard_loop1_loop0.body held a
      iter1 transposed1 out1)
    (iter, transposed, out)

/-- [moulin_mpc::maps::hadamard]: loop body 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.hadamard_loop1.body
  (held : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (transposed : Bool)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let (transposed1, out1) ←
      maps.hadamard_loop1_loop0
        { start := 0#usize, «end» := moulin_core.hadamard.PALEY } transposed
        held out a
    ok (cont (iter1, transposed1, out1))

/-- [moulin_mpc::maps::hadamard]: loop 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.hadamard_loop1
  (iter : core.ops.range.Range Std.Usize) (transposed : Bool)
  (held : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, transposed1, out1) => maps.hadamard_loop1.body held iter1
      transposed1 out1)
    (iter, transposed, out)

/-- [moulin_mpc::maps::hadamard]: loop body 3:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.hadamard_loop2.body
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← maps.LIFT
    let i3 ← lift (core.num.I64.wrapping_add i1 i2)
    let i4 ← lift (IScalar.hcast .U64 i3)
    let f ← moulin_core.field.Fp.reduce i4
    let s ← Slice.update x i f
    ok (cont (iter1, s))

/-- [moulin_mpc::maps::hadamard]: loop 3:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.hadamard_loop2
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => maps.hadamard_loop2.body out iter1 x1)
    (iter, x)

/-- [moulin_mpc::maps::hadamard]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.hadamard
  (x : Slice moulin_core.field.Fp) (transposed : Bool) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len x
  let i1 ← moulin_core.hadamard.ORDER
  massert (i = i1)
  let i2 ← moulin_core.hadamard.ORDER
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i2
  let held ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let i3 ← moulin_core.hadamard.ORDER
  let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i3
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v1
  let i4 ← moulin_core.hadamard.ORDER
  let held1 ← maps.hadamard_loop0 { start := 0#usize, «end» := i4 } x held
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) held1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s1 ← moulin_core.hadamard.sylvester s
  let v3 := deref_mut_back1 s1
  let held2 := deref_mut_back v3
  let out1 ←
    maps.hadamard_loop1
      { start := 0#usize, «end» := moulin_core.hadamard.PALEY } transposed
      held2 out
  let i5 ← moulin_core.hadamard.ORDER
  maps.hadamard_loop2 { start := 0#usize, «end» := i5 } x out1

/-- [moulin_mpc::maps::reverse_and_scale]: loop body 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.reverse_and_scale_loop0_loop0.body
  (scale : moulin_core.field.Fp) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← moulin_core.ntt.N * b
    let i1 ← i + k
    let low ← Slice.index_usize x i1
    let i2 ← moulin_core.ntt.N * b
    let i3 ← i2 + moulin_core.ntt.N
    let i4 ← i3 - 1#usize
    let i5 ← i4 - k
    let high ← Slice.index_usize x i5
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul high scale
    let i6 ← moulin_core.ntt.N * b
    let i7 ← i6 + k
    let x1 ← Slice.update x i7 f
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul low scale
    let i8 ← moulin_core.ntt.N * b
    let i9 ← i8 + moulin_core.ntt.N
    let i10 ← i9 - 1#usize
    let i11 ← i10 - k
    let s ← Slice.update x1 i11 f1
    ok (cont (iter1, s))

/-- [moulin_mpc::maps::reverse_and_scale]: loop 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.reverse_and_scale_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (scale : moulin_core.field.Fp) (b : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => maps.reverse_and_scale_loop0_loop0.body scale b iter1
      x1)
    (iter, x)

/-- [moulin_mpc::maps::reverse_and_scale]: loop body 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.reverse_and_scale_loop0.body
  (scale : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← moulin_core.ntt.N / 2#usize
    let x1 ←
      maps.reverse_and_scale_loop0_loop0 { start := 0#usize, «end» := i } x
        scale b
    ok (cont (iter1, x1))

/-- [moulin_mpc::maps::reverse_and_scale]: loop 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.reverse_and_scale_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (scale : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => maps.reverse_and_scale_loop0.body scale iter1 x1)
    (iter, x)

/-- [moulin_mpc::maps::reverse_and_scale]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.reverse_and_scale
  (x : Slice moulin_core.field.Fp) (scale : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len x
  let i1 ← i / moulin_core.ntt.N
  maps.reverse_and_scale_loop0 { start := 0#usize, «end» := i1 } x scale

/-- [moulin_mpc::maps::transform]: loop body 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.transform_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (to_slots : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × Bool) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    if to_slots
    then
      let i ← moulin_core.ntt.N * b
      let i1 ← moulin_core.ntt.N * b
      let i2 ← i1 + moulin_core.ntt.N
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) x
          { start := i, «end» := i2 }
      let s1 ← moulin_core.ntt.forward s
      let x1 := index_mut_back s1
      ok (cont (iter1, x1, true))
    else
      let i ← moulin_core.ntt.N * b
      let i1 ← moulin_core.ntt.N * b
      let i2 ← i1 + moulin_core.ntt.N
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) x
          { start := i, «end» := i2 }
      let s1 ← moulin_core.ntt.inverse s
      let x1 := index_mut_back s1
      ok (cont (iter1, x1, false))

/-- [moulin_mpc::maps::transform]: loop 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.transform_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (to_slots : Bool) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1, to_slots1) => maps.transform_loop.body iter1 x1 to_slots1)
    (iter, x, to_slots)

/-- [moulin_mpc::maps::transform]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.transform
  (x : Slice moulin_core.field.Fp) (to_slots : Bool) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len x
  let i1 ← i / moulin_core.ntt.N
  maps.transform_loop { start := 0#usize, «end» := i1 } x to_slots

/-- [moulin_mpc::maps::{moulin_mpc::maps::Map}::transpose]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.Map.transpose
  (self : maps.Map) (x : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  match self with
  | maps.Map.Ntt =>
    let i ← lift (UScalar.hcast .I64 moulin_core.ntt.N)
    let f ← moulin_core.field.Fp.from_i64 i
    let x1 ← maps.reverse_and_scale x f
    maps.transform x1 false
  | maps.Map.InverseNtt =>
    let x1 ← maps.transform x true
    let i ← lift (UScalar.hcast .I64 moulin_core.ntt.N)
    let f ← moulin_core.field.Fp.from_i64 i
    let f1 ← moulin_core.field.Fp.inv f
    maps.reverse_and_scale x1 f1
  | maps.Map.Hadamard => maps.hadamard x true
  | maps.Map.OneHot => maps.one_hot_transposed x

/-- [moulin_mpc::maps::one_hot]: loop body 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.one_hot_loop0_loop0.body
  (bit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some set =>
    let i ← lift (set &&& bit)
    if i = 0#usize
    then
      let f ← Slice.index_usize x set
      let i1 ← lift (set ||| bit)
      let f1 ← Slice.index_usize x i1
      let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let s ← Slice.update x set f2
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [moulin_mpc::maps::one_hot]: loop 1:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.one_hot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (bit : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => maps.one_hot_loop0_loop0.body bit iter1 x1)
    (iter, x)

/-- [moulin_mpc::maps::one_hot]: loop body 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.maps.one_hot_loop0.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let bit ← 1#usize <<< i
    let i1 ← maps.SETS
    let x1 ← maps.one_hot_loop0_loop0 { start := 0#usize, «end» := i1 } x bit
    ok (cont (iter1, x1))

/-- [moulin_mpc::maps::one_hot]: loop 0:
    Source: 'moulin/mpc/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_mpc.maps.one_hot_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => maps.one_hot_loop0.body iter1 x1)
    (iter, x)

/-- [moulin_mpc::maps::one_hot]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.one_hot
  (x : Slice moulin_core.field.Fp) : Result (Slice moulin_core.field.Fp) := do
  let i := Slice.len x
  let i1 ← maps.SETS
  massert (i = i1)
  let i2 ← moulin_core.dist.TOP_BITS
  maps.one_hot_loop0 { start := 0#usize, «end» := i2 } x

/-- [moulin_mpc::maps::{moulin_mpc::maps::Map}::apply]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.Map.apply
  (self : maps.Map) (x : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  match self with
  | maps.Map.Ntt => maps.transform x true
  | maps.Map.InverseNtt => maps.transform x false
  | maps.Map.Hadamard => maps.hadamard x false
  | maps.Map.OneHot => maps.one_hot x

/-- [moulin_mpc::maps::{impl core::clone::Clone for moulin_mpc::maps::Map}::clone]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.Map.Insts.CoreCloneClone.clone
  (self : maps.Map) : Result maps.Map := do
  ok self

/-- Trait implementation: [moulin_mpc::maps::{impl core::clone::Clone for moulin_mpc::maps::Map}]
    Source: 'moulin/mpc/src/maps.rs' -/
@[reducible]
def _root_.moulin_mpc.maps.Map.Insts.CoreCloneClone : core.clone.Clone maps.Map := {
  clone := maps.Map.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::maps::{impl core::marker::Copy for moulin_mpc::maps::Map}]
    Source: 'moulin/mpc/src/maps.rs' -/
@[reducible]
def _root_.moulin_mpc.maps.Map.Insts.CoreMarkerCopy : core.marker.Copy maps.Map := {
  cloneInst := maps.Map.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::maps::{impl core::marker::StructuralPartialEq for moulin_mpc::maps::Map}]
    Source: 'moulin/mpc/src/maps.rs' -/
@[reducible]
def _root_.moulin_mpc.maps.Map.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq maps.Map := {
}

/-- [moulin_mpc::maps::{impl core::cmp::PartialEq<moulin_mpc::maps::Map> for moulin_mpc::maps::Map}::eq]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.Map.Insts.CoreCmpPartialEqMap.eq
  (self : maps.Map) (other : maps.Map) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_mpc::maps::{impl core::cmp::PartialEq<moulin_mpc::maps::Map> for moulin_mpc::maps::Map}]
    Source: 'moulin/mpc/src/maps.rs' -/
@[reducible]
impl_def maps.Map.Insts.CoreCmpPartialEqMap : core.cmp.PartialEq maps.Map
  maps.Map := {
  eq := maps.Map.Insts.CoreCmpPartialEqMap.eq
  ne := core.cmp.PartialEq.ne.trait_default maps.Map.Insts.CoreCmpPartialEqMap
}

/-- [moulin_mpc::maps::{impl core::cmp::Eq for moulin_mpc::maps::Map}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/maps.rs' -/
def _root_.moulin_mpc.maps.Map.Insts.CoreCmpEq.assert_fields_are_eq
  (self : maps.Map) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::maps::{impl core::cmp::Eq for moulin_mpc::maps::Map}]
    Source: 'moulin/mpc/src/maps.rs' -/
@[reducible]
def _root_.moulin_mpc.maps.Map.Insts.CoreCmpEq : core.cmp.Eq maps.Map := {
  partialEqInst := maps.Map.Insts.CoreCmpPartialEqMap
  assert_fields_are_eq := maps.Map.Insts.CoreCmpEq.assert_fields_are_eq
}

end moulin_mpc
