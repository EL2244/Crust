-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLevers.Types
import Rust.GlazeLevers.Models
import Rust.GlazeLevers.Ext
import Rust.GlazeLevers.Funs.Class
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::ring::PSI]
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.ring.PSI : moulin_mpc.ring.int192.I192 :=
  Array.make 3#usize [
    10860229282652658146#u64, 8661779273300012883#u64, 3#u64
    ]

/-- [glaze_lasting_levers::ring::OVER_PSI]
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.ring.OVER_PSI : moulin_mpc.ring.int192.I192 :=
  Array.make 3#usize [
    15557619142556152154#u64, 15149953473128106809#u64, 5#u64
    ]

/-- [glaze_lasting_levers::ring::OVER_N]
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.ring.OVER_N : moulin_mpc.ring.int192.I192 :=
  Array.make 3#usize [
    18446744073709541417#u64, 17293822569102704639#u64, 15#u64
    ]

/-- [glaze_lasting_levers::ring::RUN]
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.ring.RUN : Std.Usize := 64#usize

/-- [glaze_lasting_levers::ring::MINUS_Q]
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.ring.MINUS_Q : Result moulin_core.field.Fp :=
  moulin_core.field.Fp.residue 7137273400308#u64

/-- [glaze_lasting_levers::ring::powers]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.powers_loop.body
  (x : glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (power : glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.four.Four) × glaze_lasting.zq.Zq) (alloc.vec.Vec
    glaze_lasting.zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let a := Array.repeat 4#usize power
    let f ← glaze_lasting.zq.four.Four.of a
    let out1 ← alloc.vec.Vec.push out f
    let power1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul power x
    ok (cont (iter1, out1, power1))

/-- [glaze_lasting_levers::ring::powers]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.powers_loop
  (iter : core.ops.range.Range Std.Usize) (x : glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (power : glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.four.Four)
  := do
  loop
    (fun (iter1, out1, power1) => ring.powers_loop.body x iter1 out1 power1)
    (iter, out, power)

/-- [glaze_lasting_levers::ring::powers]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.powers
  (first : glaze_lasting.zq.Zq) (x : glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.four.Four)
  := do
  let out :=
    alloc.vec.Vec.with_capacity glaze_lasting.zq.four.Four
      glaze_lasting_samples.params.DEGREE
  ring.powers_loop
    { start := 0#usize, «end» := glaze_lasting_samples.params.DEGREE } x out
    first

/-- [glaze_lasting_levers::ring::butterfly]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.butterfly
  (x : Slice glaze_lasting.zq.four.Four) (j : Std.Usize) (len : Std.Usize)
  (root : glaze_lasting.zq.four.Four) :
  Result (Slice glaze_lasting.zq.four.Four)
  := do
  let f ← Slice.index_usize x j
  let i ← j + len
  let f1 ← Slice.index_usize x i
  let f2 ← glaze_lasting.zq.four.Four.times f1 root
  let (f3, f4) ← glaze_lasting.zq.four.Four.both f f2
  let x1 ← Slice.update x j f3
  let i1 ← j + len
  Slice.update x1 i1 f4

/-- [glaze_lasting_levers::ring::forward]: loop body 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop0.body
  (x : Slice glaze_lasting.zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some i =>
    let i1 ← glaze_lasting.zq.four.LANES * glaze_lasting_samples.params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let f ←
      glaze_lasting.zq.four.Four.gather x i3
        glaze_lasting_samples.params.DEGREE
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v i
    let v1 := index_mut_back f
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting_levers::ring::forward]: loop 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.forward_loop0_loop0.body x g iter1 four1)
    (iter, four)

/-- [glaze_lasting_levers::ring::forward]: loop body 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop1_loop0_loop0.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four) (len : Std.Usize)
  (k : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some j =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← core.num.U8.reverse_bits k
    let i1 ← lift (UScalar.cast .Usize i)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) roots i1
    let s1 ← ring.butterfly s j len f
    let v1 := deref_mut_back1 s1
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting_levers::ring::forward]: loop 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.forward_loop0_loop1_loop0_loop0.body roots len
      k iter1 four1)
    (iter, four)

/-- [glaze_lasting_levers::ring::forward]: loop body 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop1_loop0.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (k : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)) ×
    Std.U8) ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, k))
  | some block =>
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← 2#usize * len
    let i3 ← i2 * block
    let i4 ← i3 + len
    let four1 ←
      ring.forward_loop0_loop1_loop0_loop0 { start := i1, «end» := i4 } roots
        four len k
    let k1 ← lift (core.num.U8.wrapping_add k 1#u8)
    ok (cont (iter1, four1, k1))

/-- [glaze_lasting_levers::ring::forward]: loop 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × Std.U8)
  := do
  loop
    (fun (iter1, four1, k1) => ring.forward_loop0_loop1_loop0.body roots len
      iter1 four1 k1)
    (iter, four, k)

/-- [glaze_lasting_levers::ring::forward]: loop body 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop1.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result (ControlFlow ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × Std.Usize × Std.U8)
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  if len >= 1#usize
  then
    let i ← 2#usize * len
    let i1 ← glaze_lasting_samples.params.DEGREE / i
    let (four1, k1) ←
      ring.forward_loop0_loop1_loop0 { start := 0#usize, «end» := i1 } roots
        four len k
    let len1 ← len / 2#usize
    ok (cont (four1, len1, k1))
  else ok (done four)

/-- [glaze_lasting_levers::ring::forward]: loop 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop1
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (four1, len1, k1) => ring.forward_loop0_loop1.body roots four1 len1
      k1)
    (four, len, k)

/-- [glaze_lasting_levers::ring::forward]: loop body 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop2.body
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq)) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v i
    let i1 ← glaze_lasting.zq.four.LANES * glaze_lasting_samples.params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let x1 ←
      glaze_lasting.zq.four.Four.scatter f x i3
        glaze_lasting_samples.params.DEGREE
    ok (cont (iter1, x1))

/-- [glaze_lasting_levers::ring::forward]: loop 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.forward_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, x1) => ring.forward_loop0_loop2.body four g iter1 x1)
    (iter, x)

/-- [glaze_lasting_levers::ring::forward]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.forward_loop0.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four))) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some g =>
    let four1 ←
      ring.forward_loop0_loop0
        { start := 0#usize, «end» := glaze_lasting_samples.params.DEGREE } x
        four g
    let len ← glaze_lasting_samples.params.DEGREE / 2#usize
    let four2 ← ring.forward_loop0_loop1 roots four1 len 1#u8
    let x1 ←
      ring.forward_loop0_loop2
        { start := 0#usize, «end» := glaze_lasting_samples.params.DEGREE } x
        four2 g
    ok (cont (iter1, x1, four2))

/-- [glaze_lasting_levers::ring::forward]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.forward_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, x1, four1) => ring.forward_loop0.body roots iter1 x1 four1)
    (iter, x, four)

/-- [glaze_lasting_levers::ring::forward]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.forward
  (x : Slice glaze_lasting.zq.Zq) : Result (Slice glaze_lasting.zq.Zq) := do
  let z ← glaze_lasting.zq.Zq.from_big ring.PSI
  let roots ← ring.powers glaze_lasting.zq.Zq.ONE z
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO glaze_lasting_samples.params.DEGREE
  let four ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v
  let i := Slice.len x
  let i1 ← glaze_lasting.zq.four.LANES * glaze_lasting_samples.params.DEGREE
  let i2 ← core.num.Usize.div_ceil i i1
  ring.forward_loop0 { start := 0#usize, «end» := i2 } x roots four

/-- [glaze_lasting_levers::ring::backward]: loop body 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop0.body
  (x : Slice glaze_lasting.zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some i =>
    let i1 ← glaze_lasting.zq.four.LANES * glaze_lasting_samples.params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let f ←
      glaze_lasting.zq.four.Four.gather x i3
        glaze_lasting_samples.params.DEGREE
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v i
    let v1 := index_mut_back f
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting_levers::ring::backward]: loop 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.backward_loop0_loop0.body x g iter1 four1)
    (iter, four)

/-- [glaze_lasting_levers::ring::backward]: loop body 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop1_loop0_loop0.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four) (len : Std.Usize)
  (block : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some j =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← i1 + j
    let i3 ← glaze_lasting_samples.params.DEGREE / len
    let i4 ← j * i3
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) roots i4
    let s1 ← ring.butterfly s i2 len f
    let v1 := deref_mut_back1 s1
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting_levers::ring::backward]: loop 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four) (len : Std.Usize)
  (block : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.backward_loop0_loop1_loop0_loop0.body roots len
      block iter1 four1)
    (iter, four)

/-- [glaze_lasting_levers::ring::backward]: loop body 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop1_loop0.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some block =>
    let four1 ←
      ring.backward_loop0_loop1_loop0_loop0 { start := 0#usize, «end» := len }
        four roots len block
    ok (cont (iter1, four1))

/-- [glaze_lasting_levers::ring::backward]: loop 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four) (len : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.backward_loop0_loop1_loop0.body roots len iter1
      four1)
    (iter, four)

/-- [glaze_lasting_levers::ring::backward]: loop body 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop1.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (len : Std.Usize) :
  Result (ControlFlow ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × Std.Usize) (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  if len < glaze_lasting_samples.params.DEGREE
  then
    let i ← 2#usize * len
    let i1 ← glaze_lasting_samples.params.DEGREE / i
    let four1 ←
      ring.backward_loop0_loop1_loop0 { start := 0#usize, «end» := i1 } four
        roots len
    let len1 ← len * 2#usize
    ok (cont (four1, len1))
  else ok (done four)

/-- [glaze_lasting_levers::ring::backward]: loop 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop1
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four) (len : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (four1, len1) => ring.backward_loop0_loop1.body roots four1 len1)
    (four, len)

/-- [glaze_lasting_levers::ring::backward]: loop body 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop2.body
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (scales : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq)) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) scales i
    let f2 ← glaze_lasting.zq.four.Four.times f f1
    let i1 ← glaze_lasting.zq.four.LANES * glaze_lasting_samples.params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let x1 ←
      glaze_lasting.zq.four.Four.scatter f2 x i3
        glaze_lasting_samples.params.DEGREE
    ok (cont (iter1, x1))

/-- [glaze_lasting_levers::ring::backward]: loop 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.backward_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (scales : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, x1) => ring.backward_loop0_loop2.body four scales g iter1 x1)
    (iter, x)

/-- [glaze_lasting_levers::ring::backward]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.backward_loop0.body
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (scales : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four))) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some g =>
    let four1 ←
      ring.backward_loop0_loop0
        { start := 0#usize, «end» := glaze_lasting_samples.params.DEGREE } x
        four g
    let four2 ← ring.backward_loop0_loop1 four1 roots 1#usize
    let x1 ←
      ring.backward_loop0_loop2
        { start := 0#usize, «end» := glaze_lasting_samples.params.DEGREE } x
        four2 scales g
    ok (cont (iter1, x1, four2))

/-- [glaze_lasting_levers::ring::backward]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.backward_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (roots : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (scales : alloc.vec.Vec glaze_lasting.zq.four.Four) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, x1, four1) => ring.backward_loop0.body roots scales iter1 x1
      four1)
    (iter, x, four)

/-- [glaze_lasting_levers::ring::backward]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.backward
  (x : Slice glaze_lasting.zq.Zq) : Result (Slice glaze_lasting.zq.Zq) := do
  let back ← glaze_lasting.zq.Zq.from_big ring.OVER_PSI
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO glaze_lasting_samples.params.DEGREE
  let four ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v
  let roots ← ring.powers glaze_lasting.zq.Zq.ONE back
  let z ← glaze_lasting.zq.Zq.from_big ring.OVER_N
  let scales ← ring.powers z back
  let i := Slice.len x
  let i1 ← glaze_lasting.zq.four.LANES * glaze_lasting_samples.params.DEGREE
  let i2 ← core.num.Usize.div_ceil i i1
  ring.backward_loop0 { start := 0#usize, «end» := i2 } x four roots scales

/-- [glaze_lasting_levers::ring::slots]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.slots_loop.body
  (x : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← moulin_core.field.P
    let i4 ← lift (UScalar.hcast .I128 i3)
    let i5 ← i4 <<< 20#i32
    let i6 ← lift (core.num.I128.wrapping_add i2 i5)
    let i7 ← lift (IScalar.hcast .U128 i6)
    let f ← moulin_core.field.Fp.reduce_wide i7
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let v1 := index_mut_back f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::slots]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.slots_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => ring.slots_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::slots]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.slots
  (x : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len x
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len x
  let out1 ← ring.slots_loop { start := 0#usize, «end» := i1 } x out
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← moulin_core.ntt.forward_each s
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

/-- [glaze_lasting_levers::ring::from_slots]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.from_slots
  (w : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let v ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone w
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← moulin_core.ntt.inverse_each s
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

/-- [glaze_lasting_levers::ring::functional]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.functional_loop.body
  (u : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (n : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i % glaze_lasting_samples.params.DEGREE
    let value ←
      if i1 = 0#usize
      then
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) u
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v i
      else
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) u
        let i2 ← i + glaze_lasting_samples.params.DEGREE
        let i3 ← i % glaze_lasting_samples.params.DEGREE
        let i4 ← 2#usize * i3
        let i5 ← i2 - i4
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v i5
        moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul value n
    let i2 ← moulin_core.field.Fp.centred f
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::functional]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.functional_loop
  (iter : core.ops.range.Range Std.Usize)
  (u : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (n : moulin_core.field.Fp) (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => ring.functional_loop.body u n iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::functional]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.functional
  (w : Slice moulin_core.field.Fp) : Result (alloc.vec.Vec Std.I64) := do
  let u ← ring.from_slots w
  let i ← lift (UScalar.cast .U64 glaze_lasting_samples.params.DEGREE)
  let n ← moulin_core.field.Fp.residue i
  let i1 := Slice.len w
  let out ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
  let i2 := Slice.len w
  ring.functional_loop { start := 0#usize, «end» := i2 } u n out

/-- [glaze_lasting_levers::ring::flip]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.flip_loop.body
  (x : Slice glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i % glaze_lasting_samples.params.DEGREE
    let z ←
      if i1 = 0#usize
      then Slice.index_usize x i
      else
        do
        let i2 ← i + glaze_lasting_samples.params.DEGREE
        let i3 ← i % glaze_lasting_samples.params.DEGREE
        let i4 ← 2#usize * i3
        let i5 ← i2 - i4
        let z1 ← Slice.index_usize x i5
        glaze_lasting.zq.Zq.Insts.CoreOpsArithNegZq.neg z1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) out i
    let out1 := index_mut_back z
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::flip]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.flip_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, out1) => ring.flip_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::flip]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.flip
  (x : Slice glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  let i := Slice.len x
  let out ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i
  let i1 := Slice.len x
  ring.flip_loop { start := 0#usize, «end» := i1 } x out

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop body 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop0.body
  (store : Array Std.U8 64#usize) (class1 : class.Class)
  (sid : Array Std.U8 64#usize) (samples : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (starts : alloc.vec.Vec glaze_lasting.zq.many.Start) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.many.Start)) (alloc.vec.Vec glaze_lasting.zq.many.Start))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done starts)
  | some j =>
    if j < samples
    then
      let s ← lift (Array.to_slice store)
      let i ← class.Class.number class1
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      let s2 ← lift (Array.to_slice sid)
      let i1 ← lift (UScalar.cast .U16 j)
      let a ← lift (core.num.U16.to_le_bytes i1)
      let s3 ← lift (Array.to_slice a)
      let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
      let s5 ←
        glaze_lasting.zq.many.Start.new none (Rust.toStr "glaze-levers/vector") s s4
      let starts1 ← alloc.vec.Vec.push starts s5
      ok (cont (iter1, starts1))
    else ok (cont (iter1, starts))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store : Array Std.U8 64#usize)
  (class1 : class.Class) (sid : Array Std.U8 64#usize) (samples : Std.Usize)
  (starts : alloc.vec.Vec glaze_lasting.zq.many.Start) :
  Result (alloc.vec.Vec glaze_lasting.zq.many.Start)
  := do
  loop
    (fun (iter1, starts1) => ring.Vectors.new_loop0_loop0.body store class1 sid
      samples iter1 starts1)
    (iter, starts)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop body 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop1_loop0_loop0.body
  (samples : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (drawn : alloc.vec.Vec glaze_lasting.zq.Zq) (first : Std.Usize)
  (l : Std.Usize) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (hat : alloc.vec.Vec glaze_lasting.zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some u =>
    let i ← l * size
    let i1 ← glaze_lasting.zq.four.LANES * rank
    let i2 ← i1 * g
    let i3 ← i + i2
    let «from» ← i3 + u
    let s := alloc.vec.Vec.deref drawn
    let f ← glaze_lasting.zq.four.Four.gather s «from» rank
    let i4 ← g * samples
    let i5 ← i4 + first
    let i6 ← i5 + l
    let i7 ← i6 * rank
    let i8 ← i7 + u
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) hat i8
    let hat1 := index_mut_back f
    ok (cont (iter1, hat1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (samples : Std.Usize)
  (rank : Std.Usize) (hat : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (size : Std.Usize) (drawn : alloc.vec.Vec glaze_lasting.zq.Zq)
  (first : Std.Usize) (l : Std.Usize) (g : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.four.Four)
  := do
  loop
    (fun (iter1, hat1) => ring.Vectors.new_loop0_loop1_loop0_loop0.body samples
      rank size drawn first l g iter1 hat1)
    (iter, hat)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop body 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop1_loop0.body
  (samples : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (drawn : alloc.vec.Vec glaze_lasting.zq.Zq) (first : Std.Usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (hat : alloc.vec.Vec glaze_lasting.zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some g =>
    let hat1 ←
      ring.Vectors.new_loop0_loop1_loop0_loop0
        { start := 0#usize, «end» := rank } samples rank hat size drawn first l
        g
    ok (cont (iter1, hat1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (samples : Std.Usize)
  (rank : Std.Usize) (hat : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (size : Std.Usize) (drawn : alloc.vec.Vec glaze_lasting.zq.Zq)
  (first : Std.Usize) (l : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.four.Four)
  := do
  loop
    (fun (iter1, hat1) => ring.Vectors.new_loop0_loop1_loop0.body samples rank
      size drawn first l iter1 hat1)
    (iter, hat)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop body 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop1.body
  (samples : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (drawn : alloc.vec.Vec glaze_lasting.zq.Zq) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (hat : alloc.vec.Vec glaze_lasting.zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some l =>
    let i ← glaze_lasting_samples.params.DEGREE / glaze_lasting.zq.four.LANES
    let hat1 ←
      ring.Vectors.new_loop0_loop1_loop0 { start := 0#usize, «end» := i }
        samples rank hat size drawn first l
    ok (cont (iter1, hat1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (samples : Std.Usize)
  (rank : Std.Usize) (hat : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (size : Std.Usize) (drawn : alloc.vec.Vec glaze_lasting.zq.Zq)
  (first : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.four.Four)
  := do
  loop
    (fun (iter1, hat1) => ring.Vectors.new_loop0_loop1.body samples rank size
      drawn first iter1 hat1)
    (iter, hat)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0.body
  (store : Array Std.U8 64#usize) (class1 : class.Class)
  (sid : Array Std.U8 64#usize) (samples : Std.Usize) (rank : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (hat : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (drawn : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.four.Four) × (alloc.vec.Vec glaze_lasting.zq.Zq))
    (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some run =>
    let first ← glaze_lasting.lanes.LANES * run
    let starts :=
      alloc.vec.Vec.with_capacity glaze_lasting.zq.many.Start
        glaze_lasting.lanes.LANES
    let i ← first + glaze_lasting.lanes.LANES
    let starts1 ←
      ring.Vectors.new_loop0_loop0 { start := first, «end» := i } store class1
        sid samples starts
    let s := alloc.vec.Vec.deref starts1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut drawn)
    let s2 ← glaze_lasting.zq.many.fill s size s1
    let i1 := alloc.vec.Vec.len starts1
    let drawn1 := deref_mut_back s2
    let hat1 ←
      ring.Vectors.new_loop0_loop1 { start := 0#usize, «end» := i1 } samples
        rank hat size drawn1 first
    ok (cont (iter1, hat1, drawn1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.new_loop0
  (iter : core.ops.range.Range Std.Usize) (store : Array Std.U8 64#usize)
  (class1 : class.Class) (sid : Array Std.U8 64#usize) (samples : Std.Usize)
  (rank : Std.Usize) (hat : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (size : Std.Usize) (drawn : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.four.Four)
  := do
  loop
    (fun (iter1, hat1, drawn1) => ring.Vectors.new_loop0.body store class1 sid
      samples rank size iter1 hat1 drawn1)
    (iter, hat, drawn)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::new]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.Vectors.new
  (store : Array Std.U8 64#usize) (class1 : class.Class)
  (sid : Array Std.U8 64#usize) (samples : Std.Usize) (rank : Std.Usize) :
  Result ring.Vectors
  := do
  let i ← glaze_lasting_samples.params.DEGREE / glaze_lasting.zq.four.LANES
  let i1 ← i * samples
  let i2 ← i1 * rank
  let hat ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO i2
  let size ← glaze_lasting_samples.params.DEGREE * rank
  let i3 ← glaze_lasting.lanes.LANES * size
  let drawn ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i3
  let i4 ← core.num.Usize.div_ceil samples glaze_lasting.lanes.LANES
  let hat1 ←
    ring.Vectors.new_loop0 { start := 0#usize, «end» := i4 } store class1 sid
      samples rank hat size drawn
  ok { samples, rank, hat := hat1 }

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::at]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.Vectors.at
  (self : ring.Vectors) (g : Std.Usize) (j : Std.Usize) :
  Result (Slice glaze_lasting.zq.four.Four)
  := do
  let i ← g * self.samples
  let i1 ← i + j
  let «from» ← i1 * self.rank
  let i2 ← «from» + self.rank
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    glaze_lasting.zq.four.Four) self.hat { start := «from», «end» := i2 }

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::inner]: loop body 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.inner_loop0_loop0.body
  (x : Slice glaze_lasting.zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (here : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done here)
  | some u =>
    let i ← glaze_lasting_samples.params.DEGREE * u
    let i1 ← glaze_lasting.zq.four.LANES * g
    let i2 ← i + i1
    let f ← glaze_lasting.zq.four.Four.at x i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) here
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v u
    let v1 := index_mut_back f
    let here1 := deref_mut_back v1
    ok (cont (iter1, here1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::inner]: loop 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.inner_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_lasting.zq.Zq)
  (here : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, here1) => ring.Vectors.inner_loop0_loop0.body x g iter1 here1)
    (iter, here)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::inner]: loop body 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.inner_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (here : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let s ← ring.Vectors.at { samples := i, rank := i1, hat := v } g j
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) here
    let s1 := alloc.vec.Vec.deref v1
    let f ← glaze_lasting.zq.four.products s s1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let i2 ← glaze_lasting_samples.params.DEGREE * j
    let i3 ← glaze_lasting.zq.four.LANES * g
    let i4 ← i2 + i3
    let s3 ← glaze_lasting.zq.four.Four.scatter f s2 i4 1#usize
    let v3 := deref_mut_back1 s3
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::inner]: loop 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.inner_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => ring.Vectors.inner_loop0_loop1.body i i1 v here g
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::inner]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.inner_loop0.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (x : Slice glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let here1 ←
      ring.Vectors.inner_loop0_loop0 { start := 0#usize, «end» := i1 } x here g
    let out1 ←
      ring.Vectors.inner_loop0_loop1 { start := 0#usize, «end» := i } i i1 v
        out here1 g
    ok (cont (iter1, out1, here1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::inner]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.inner_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (x : Slice glaze_lasting.zq.Zq)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1, here1) => ring.Vectors.inner_loop0.body i i1 v x iter1
      out1 here1)
    (iter, out, here)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::inner]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.Vectors.inner
  (self : ring.Vectors) (x : Slice glaze_lasting.zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let i ← glaze_lasting_samples.params.DEGREE * self.samples
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO self.rank
  let here ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v1
  let i1 ← glaze_lasting_samples.params.DEGREE / glaze_lasting.zq.four.LANES
  ring.Vectors.inner_loop0 { start := 0#usize, «end» := i1 } self.samples
    self.rank self.hat x out here

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop0.body
  (products : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (leads : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leads)
  | some p =>
    let a ← Slice.index_usize products p
    let i ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize products p
    let i1 ← Array.index_usize a1 1#usize
    let a2 ← Slice.index_usize products p
    let i2 ← Array.index_usize a2 0#usize
    let (b, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        leads i2
    let leads1 := index_mut_back (b || (i != i1))
    ok (cont (iter1, leads1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop0
  (iter : core.ops.range.Range Std.Usize)
  (products : Slice (Array Std.Usize 2#usize)) (leads : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, leads1) => ring.Vectors.bilinear_loop0.body products iter1
      leads1)
    (iter, leads)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop body 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0_loop0.body
  (self : ring.Vectors) (t : Slice glaze_lasting.zq.Zq) (g : Std.Usize)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)) ×
    Std.Usize) ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (whole, half, «at»))
  | some v =>
    let i ← glaze_lasting_samples.params.DEGREE * «at»
    let i1 ← glaze_lasting.zq.four.LANES * g
    let i2 ← i + i1
    let value ← glaze_lasting.zq.four.Four.at t i2
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) whole
    let i3 ← self.rank * u
    let i4 ← i3 + v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v1 i4
    let v2 := index_mut_back value
    let whole1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) whole1
    let i5 ← self.rank * v
    let i6 ← i5 + u
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v3 i6
    let (whole2, value1) ←
      if v = u
      then
        let v4 := index_mut_back1 value
        let whole3 := deref_mut_back1 v4
        ok (whole3, value)
      else
        do
        let value2 ← glaze_lasting.zq.four.Four.twice value
        let v4 := index_mut_back1 value
        let whole3 := deref_mut_back1 v4
        ok (whole3, value2)
    let (v4, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) half
    let i7 ← self.rank * u
    let i8 ← i7 + v
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v4 i8
    let at1 ← «at» + 1#usize
    let v5 := index_mut_back2 value1
    let half1 := deref_mut_back2 v5
    ok (cont (iter1, whole2, half1, at1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0_loop0
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize)
  (t : Slice glaze_lasting.zq.Zq)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) («at» : Std.Usize) (u : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × Std.Usize)
  := do
  loop
    (fun (iter1, whole1, half1, at1) =>
      ring.Vectors.bilinear_loop1_loop0_loop0.body self t g u iter1 whole1
      half1 at1)
    (iter, whole, half, «at»)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop body 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0.body
  (self : ring.Vectors) (t : Slice glaze_lasting.zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)) ×
    Std.Usize) ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (whole, half))
  | some u =>
    let (whole1, half1, at1) ←
      ring.Vectors.bilinear_loop1_loop0_loop0 self
        { start := u, «end» := self.rank } t whole half g «at» u
    ok (cont (iter1, whole1, half1, at1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize)
  (t : Slice glaze_lasting.zq.Zq)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) («at» : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.four.Four)))
  := do
  loop
    (fun (iter1, whole1, half1, at1) => ring.Vectors.bilinear_loop1_loop0.body
      self t g iter1 whole1 half1 at1)
    (iter, whole, half, «at»)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop body 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1_loop0.body
  (self : ring.Vectors) (leads : alloc.vec.Vec Bool)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (j : Std.Usize) (a : Slice glaze_lasting.zq.four.Four)
  (iter : core.ops.range.Range Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some u =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) leads j
    let f ←
      if b
      then
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) whole
        let i ← self.rank * u
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            glaze_lasting.zq.four.Four) v { start := i }
        glaze_lasting.zq.four.products a s
      else
        do
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice
            glaze_lasting.zq.four.Four) a { start := u }
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) half
        let i ← self.rank * u
        let i1 ← i + u
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            glaze_lasting.zq.four.Four) v { start := i1 }
        glaze_lasting.zq.four.products s s1
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) rows
    let i ← self.rank * j
    let i1 ← i + u
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) v i1
    let v1 := index_mut_back f
    let rows1 := deref_mut_back v1
    ok (cont (iter1, rows1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1_loop0
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize)
  (leads : alloc.vec.Vec Bool)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (j : Std.Usize) (a : Slice glaze_lasting.zq.four.Four) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, rows1) => ring.Vectors.bilinear_loop1_loop1_loop0.body self
      leads whole half j a iter1 rows1)
    (iter, rows)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop body 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1.body
  (self : ring.Vectors) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four) (leads : alloc.vec.Vec Bool)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let a ← ring.Vectors.at { samples := i, rank := i1, hat := v } g j
    let rows1 ←
      ring.Vectors.bilinear_loop1_loop1_loop0 self
        { start := 0#usize, «end» := self.rank } leads whole half rows j a
    ok (cont (iter1, rows1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (leads : alloc.vec.Vec Bool)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  loop
    (fun (iter1, rows1) => ring.Vectors.bilinear_loop1_loop1.body self i i1 v
      leads whole half g iter1 rows1)
    (iter, rows)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop body 6:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop2.body
  (self : ring.Vectors) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (products : Slice (Array Std.Usize 2#usize))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let a ← Slice.index_usize products p
    let i2 ← Array.index_usize a 1#usize
    let s ← ring.Vectors.at { samples := i, rank := i1, hat := v } g i2
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) rows
    let a1 ← Slice.index_usize products p
    let i3 ← Array.index_usize a1 0#usize
    let i4 ← self.rank * i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        glaze_lasting.zq.four.Four) v1 { start := i4 }
    let value ← glaze_lasting.zq.four.products s s1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let i5 ← glaze_lasting_samples.params.DEGREE * p
    let i6 ← glaze_lasting.zq.four.LANES * g
    let i7 ← i5 + i6
    let s3 ← glaze_lasting.zq.four.Four.scatter value s2 i7 1#usize
    let v3 := deref_mut_back1 s3
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop 6:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop2
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (products : Slice (Array Std.Usize 2#usize))
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => ring.Vectors.bilinear_loop1_loop2.body self i i1 v
      products rows g iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop body 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1.body
  (self : ring.Vectors) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (t : Slice glaze_lasting.zq.Zq) (products : Slice (Array Std.Usize 2#usize))
  (leads : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let (whole1, half1) ←
      ring.Vectors.bilinear_loop1_loop0 self
        { start := 0#usize, «end» := self.rank } t whole half g 0#usize
    let rows1 ←
      ring.Vectors.bilinear_loop1_loop1 self { start := 0#usize, «end» := i } i
        i1 v leads whole1 half1 rows g
    let i2 := Slice.len products
    let out1 ←
      ring.Vectors.bilinear_loop1_loop2 self { start := 0#usize, «end» := i2 }
        i i1 v products out rows1 g
    ok (cont (iter1, out1, whole1, half1, rows1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]: loop 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.bilinear_loop1
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (t : Slice glaze_lasting.zq.Zq) (products : Slice (Array Std.Usize 2#usize))
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (leads : alloc.vec.Vec Bool)
  (whole : moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.four.Four))
  (half : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.four.Four))
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1, whole1, half1, rows1) =>
      ring.Vectors.bilinear_loop1.body self i i1 v t products leads iter1 out1
      whole1 half1 rows1)
    (iter, out, whole, half, rows)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::bilinear]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.Vectors.bilinear
  (self : ring.Vectors) (t : Slice glaze_lasting.zq.Zq)
  (products : Slice (Array Std.Usize 2#usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let i := Slice.len products
  let i1 ← glaze_lasting_samples.params.DEGREE * i
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let leads ← alloc.vec.from_elem core.clone.CloneBool false self.samples
  let i2 := Slice.len products
  let leads1 ←
    ring.Vectors.bilinear_loop0 { start := 0#usize, «end» := i2 } products
      leads
  let i3 ← self.rank * self.rank
  let v1 ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO i3
  let whole ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v1
  let i4 ← self.rank * self.rank
  let v2 ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO i4
  let half ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v2
  let i5 ← self.rank * self.samples
  let v3 ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO i5
  let rows ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v3
  let i6 ← glaze_lasting_samples.params.DEGREE / glaze_lasting.zq.four.LANES
  ring.Vectors.bilinear_loop1 self { start := 0#usize, «end» := i6 }
    self.samples self.rank self.hat t products out leads1 whole half rows

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop body 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop0.body
  (turned : alloc.vec.Vec glaze_lasting.zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.four.Four)) (alloc.vec.Vec glaze_lasting.zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done here)
  | some j =>
    let s := alloc.vec.Vec.deref turned
    let i ← glaze_lasting_samples.params.DEGREE * j
    let i1 ← glaze_lasting.zq.four.LANES * g
    let i2 ← i + i1
    let f ← glaze_lasting.zq.four.Four.at s i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.four.Four) here j
    let here1 := index_mut_back f
    ok (cont (iter1, here1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop 1:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (turned : alloc.vec.Vec glaze_lasting.zq.Zq)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.four.Four)
  := do
  loop
    (fun (iter1, here1) => ring.Vectors.adjoint_loop0_loop0.body turned g iter1
      here1)
    (iter, here)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop body 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : glaze_lasting.zq.four.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_lasting.zq.four.Sums) glaze_lasting.zq.four.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    if j < i
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_lasting.zq.four.Four) here j
      let s ← ring.Vectors.at { samples := i, rank := i1, hat := v } g j
      let f1 ← Slice.index_usize s u
      let sums1 ← glaze_lasting.zq.four.Sums.add_product sums f f1
      ok (cont (iter1, sums1))
    else ok (cont (iter1, sums))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop 4:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize)
  (u : Std.Usize) (sums : glaze_lasting.zq.four.Sums) :
  Result glaze_lasting.zq.four.Sums
  := do
  loop
    (fun (iter1, sums1) => ring.Vectors.adjoint_loop0_loop1_loop0_loop0.body i
      i1 v here g u iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop body 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop1.body
  (g : Std.Usize) (u : Std.Usize) (part : Array glaze_lasting.zq.Zq 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← glaze_lasting_samples.params.DEGREE * u
    let i1 ← glaze_lasting.zq.four.LANES * g
    let i2 ← i + i1
    let i3 ← i2 + l
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) out i3
    let z1 ← Array.index_usize part l
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z1
    let out1 := index_mut_back z2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop 5:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) (g : Std.Usize) (u : Std.Usize)
  (part : Array glaze_lasting.zq.Zq 4#usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, out1) => ring.Vectors.adjoint_loop0_loop1_loop0_loop1.body g u
      part iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop body 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some run =>
    let i2 ← ring.RUN * run
    let i3 ← run + 1#usize
    let i4 ← ring.RUN * i3
    let sums ←
      ring.Vectors.adjoint_loop0_loop1_loop0_loop0 { start := i2, «end» := i4 }
        i i1 v here g u glaze_lasting.zq.four.Sums.ZERO
    let f ← glaze_lasting.zq.four.Sums.reduce sums
    let part ← glaze_lasting.zq.four.Four.residues f
    let out1 ←
      ring.Vectors.adjoint_loop0_loop1_loop0_loop1
        { start := 0#usize, «end» := glaze_lasting.zq.four.LANES } out g u part
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop 3:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize)
  (u : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, out1) => ring.Vectors.adjoint_loop0_loop1_loop0.body i i1 v
      here g u iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop body 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i2 ← core.num.Usize.div_ceil i ring.RUN
    let out1 ←
      ring.Vectors.adjoint_loop0_loop1_loop0 { start := 0#usize, «end» := i2 }
        i i1 v out here g u
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop 2:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) (g : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, out1) => ring.Vectors.adjoint_loop0_loop1.body i i1 v here g
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (turned : alloc.vec.Vec glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq) × (alloc.vec.Vec glaze_lasting.zq.four.Four))
    (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let here1 ←
      ring.Vectors.adjoint_loop0_loop0 { start := 0#usize, «end» := i } turned
        here g
    let out1 ←
      ring.Vectors.adjoint_loop0_loop1 { start := 0#usize, «end» := i1 } i i1 v
        out here1 g
    ok (cont (iter1, out1, here1))

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.Vectors.adjoint_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.four.Four)
  (turned : alloc.vec.Vec glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq)
  (here : alloc.vec.Vec glaze_lasting.zq.four.Four) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, out1, here1) => ring.Vectors.adjoint_loop0.body i i1 v turned
      iter1 out1 here1)
    (iter, out, here)

/-- [glaze_lasting_levers::ring::{glaze_lasting_levers::ring::Vectors}::adjoint]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.Vectors.adjoint
  (self : ring.Vectors) (weights : Slice glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  let turned ← ring.flip weights
  let i ← glaze_lasting_samples.params.DEGREE * self.rank
  let out ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i
  let here ←
    alloc.vec.from_elem glaze_lasting.zq.four.Four.Insts.CoreCloneClone
      glaze_lasting.zq.four.Four.ZERO self.samples
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut turned)
  let s1 ← ring.forward s
  let i1 ← glaze_lasting_samples.params.DEGREE / glaze_lasting.zq.four.LANES
  let turned1 := deref_mut_back s1
  let out1 ←
    ring.Vectors.adjoint_loop0 { start := 0#usize, «end» := i1 } self.samples
      self.rank self.hat turned1 out here
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out1)
  let s3 ← ring.backward s2
  let out2 := deref_mut_back1 s3
  let s4 := alloc.vec.Vec.deref out2
  ring.flip s4

/-- [glaze_lasting_levers::ring::top]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.top (x : glaze_lasting.zq.Zq) (bits : Std.U32) : Result Std.U64 := do
  let i ← glaze_lasting.zq.Zq.value x
  let whole ← moulin_mpc.ring.int192.I192.shl i bits
  let i1 ← moulin_mpc.ring.int192.I192.shr whole 132#u32
  let i2 ← Array.index_usize i1 0#usize
  let more ← lift (core.num.U64.wrapping_add i2 1#u64)
  let i3 ← glaze_lasting.zq.Q
  let i4 ← moulin_mpc.ring.int192.I192.mul_u64 i3 more
  let i5 ← moulin_mpc.ring.int192.I192.sub whole i4
  let i6 ← moulin_mpc.ring.int192.I192.sign i5
  let i7 ← core.hint.black_box i6
  ok (core.num.U64.wrapping_add more i7)

/-- [glaze_lasting_levers::ring::carried]: loop body 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.ring.carried_loop.body
  (carries : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize carries i
    let f ← moulin_core.field.Fp.reduce i1
    let f1 ← ring.MINUS_Q
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f2
    let out1 ← alloc.vec.Vec.push out f3
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::ring::carried]: loop 0:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.ring.carried_loop
  (iter : core.ops.range.Range Std.Usize) (carries : Slice Std.U64)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => ring.carried_loop.body carries iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::ring::carried]:
    Source: 'glaze/lasting-levers/src/ring.rs' -/
def _root_.glaze_lasting_levers.ring.carried
  (carries : Slice Std.U64) : Result (alloc.vec.Vec moulin_core.field.Fp) := do
  let i := Slice.len carries
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let i1 := Slice.len carries
  let out1 ← ring.carried_loop { start := 0#usize, «end» := i1 } carries out
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s1 ← moulin_core.ntt.forward_each s
  ok (deref_mut_back s1)

end glaze_lasting_levers
