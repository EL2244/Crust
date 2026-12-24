-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingRing.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::ring::PSI]
    Source: 'glaze/lasting/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.ring.PSI : moulin_mpc.ring.int192.I192 :=
  Array.make 3#usize [
    10860229282652658146#u64, 8661779273300012883#u64, 3#u64
    ]

/-- [glaze_lasting::ring::OVER_PSI]
    Source: 'glaze/lasting/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.ring.OVER_PSI : moulin_mpc.ring.int192.I192 :=
  Array.make 3#usize [
    15557619142556152154#u64, 15149953473128106809#u64, 5#u64
    ]

/-- [glaze_lasting::ring::OVER_N]
    Source: 'glaze/lasting/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.ring.OVER_N : moulin_mpc.ring.int192.I192 :=
  Array.make 3#usize [
    18446744073709541417#u64, 17293822569102704639#u64, 15#u64
    ]

/-- [glaze_lasting::ring::OVER_P]
    Source: 'glaze/lasting/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.ring.OVER_P : moulin_mpc.ring.int192.I192 :=
  Array.make 3#usize [
    5365816339979590190#u64, 11740977781440599113#u64, 10#u64
    ]

/-- [glaze_lasting::ring::MINUS_Q]
    Source: 'glaze/lasting/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.ring.MINUS_Q : Result moulin_core.field.Fp :=
  moulin_core.field.Fp.residue 7137273400308#u64

/-- [glaze_lasting::ring::powers]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.powers_loop.body
  (x : zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec zq.four.Four) (power : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.four.Four) × zq.Zq) (alloc.vec.Vec zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let a := Array.repeat 4#usize power
    let f ← zq.four.Four.of a
    let out1 ← alloc.vec.Vec.push out f
    let power1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul power x
    ok (cont (iter1, out1, power1))

/-- [glaze_lasting::ring::powers]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.powers_loop
  (iter : core.ops.range.Range Std.Usize) (x : zq.Zq)
  (out : alloc.vec.Vec zq.four.Four) (power : zq.Zq) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, out1, power1) => ring.powers_loop.body x iter1 out1 power1)
    (iter, out, power)

/-- [glaze_lasting::ring::powers]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.powers
  (first : zq.Zq) (x : zq.Zq) : Result (alloc.vec.Vec zq.four.Four) := do
  let out := alloc.vec.Vec.with_capacity zq.four.Four params.DEGREE
  ring.powers_loop { start := 0#usize, «end» := params.DEGREE } x out first

/-- [glaze_lasting::ring::butterfly]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.butterfly
  (x : Slice zq.four.Four) (j : Std.Usize) (len : Std.Usize)
  (root : zq.four.Four) :
  Result (Slice zq.four.Four)
  := do
  let f ← Slice.index_usize x j
  let i ← j + len
  let f1 ← Slice.index_usize x i
  let f2 ← zq.four.Four.times f1 root
  let (f3, f4) ← zq.four.Four.both f f2
  let x1 ← Slice.update x j f3
  let i1 ← j + len
  Slice.update x1 i1 f4

/-- [glaze_lasting::ring::forward]: loop body 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.forward_loop0_loop0.body
  (x : Slice zq.Zq) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some i =>
    let i1 ← zq.four.LANES * params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let f ← zq.four.Four.gather x i3 params.DEGREE
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) v i
    let v1 := index_mut_back f
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting::ring::forward]: loop 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.forward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.forward_loop0_loop0.body x g iter1 four1)
    (iter, four)

/-- [glaze_lasting::ring::forward]: loop body 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.forward_loop0_loop1_loop0_loop0.body
  (roots : alloc.vec.Vec zq.four.Four) (len : Std.Usize) (k : Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some j =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← core.num.U8.reverse_bits k
    let i1 ← lift (UScalar.cast .Usize i)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.four.Four)
        roots i1
    let s1 ← ring.butterfly s j len f
    let v1 := deref_mut_back1 s1
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting::ring::forward]: loop 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.forward_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.forward_loop0_loop1_loop0_loop0.body roots len
      k iter1 four1)
    (iter, four)

/-- [glaze_lasting::ring::forward]: loop body 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.forward_loop0_loop1_loop0.body
  (roots : alloc.vec.Vec zq.four.Four) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) (k : Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.U8)
    ((moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.U8))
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

/-- [glaze_lasting::ring::forward]: loop 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.forward_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.U8)
  := do
  loop
    (fun (iter1, four1, k1) => ring.forward_loop0_loop1_loop0.body roots len
      iter1 four1 k1)
    (iter, four, k)

/-- [glaze_lasting::ring::forward]: loop body 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.forward_loop0_loop1.body
  (roots : alloc.vec.Vec zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result (ControlFlow ((moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
    × Std.Usize × Std.U8) (moulin_core.secret.Secret (alloc.vec.Vec
    zq.four.Four)))
  := do
  if len >= 1#usize
  then
    let i ← 2#usize * len
    let i1 ← params.DEGREE / i
    let (four1, k1) ←
      ring.forward_loop0_loop1_loop0 { start := 0#usize, «end» := i1 } roots
        four len k
    let len1 ← len / 2#usize
    ok (cont (four1, len1, k1))
  else ok (done four)

/-- [glaze_lasting::ring::forward]: loop 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.forward_loop0_loop1
  (roots : alloc.vec.Vec zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (len : Std.Usize) (k : Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (four1, len1, k1) => ring.forward_loop0_loop1.body roots four1 len1
      k1)
    (four, len, k)

/-- [glaze_lasting::ring::forward]: loop body 5:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.forward_loop0_loop2.body
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq)) (Slice
    zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.four.Four)
        v i
    let i1 ← zq.four.LANES * params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let x1 ← zq.four.Four.scatter f x i3 params.DEGREE
    ok (cont (iter1, x1))

/-- [glaze_lasting::ring::forward]: loop 5:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.forward_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) :
  Result (Slice zq.Zq)
  := do
  loop
    (fun (iter1, x1) => ring.forward_loop0_loop2.body four g iter1 x1)
    (iter, x)

/-- [glaze_lasting::ring::forward]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.forward_loop0.body
  (roots : alloc.vec.Vec zq.four.Four) (iter : core.ops.range.Range Std.Usize)
  (x : Slice zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))) (Slice zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some g =>
    let four1 ←
      ring.forward_loop0_loop0 { start := 0#usize, «end» := params.DEGREE } x
        four g
    let len ← params.DEGREE / 2#usize
    let four2 ← ring.forward_loop0_loop1 roots four1 len 1#u8
    let x1 ←
      ring.forward_loop0_loop2 { start := 0#usize, «end» := params.DEGREE } x
        four2 g
    ok (cont (iter1, x1, four2))

/-- [glaze_lasting::ring::forward]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.forward_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (roots : alloc.vec.Vec zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (Slice zq.Zq)
  := do
  loop
    (fun (iter1, x1, four1) => ring.forward_loop0.body roots iter1 x1 four1)
    (iter, x, four)

/-- [glaze_lasting::ring::forward]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.forward (x : Slice zq.Zq) : Result (Slice zq.Zq) := do
  let z ← zq.Zq.from_big ring.PSI
  let roots ← ring.powers zq.Zq.ONE z
  let v ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO
      params.DEGREE
  let four ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v
  let i := Slice.len x
  let i1 ← zq.four.LANES * params.DEGREE
  let i2 ← core.num.Usize.div_ceil i i1
  ring.forward_loop0 { start := 0#usize, «end» := i2 } x roots four

/-- [glaze_lasting::ring::backward]: loop body 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.backward_loop0_loop0.body
  (x : Slice zq.Zq) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some i =>
    let i1 ← zq.four.LANES * params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let f ← zq.four.Four.gather x i3 params.DEGREE
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) v i
    let v1 := index_mut_back f
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting::ring::backward]: loop 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.backward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.backward_loop0_loop0.body x g iter1 four1)
    (iter, four)

/-- [glaze_lasting::ring::backward]: loop body 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.backward_loop0_loop1_loop0_loop0.body
  (roots : alloc.vec.Vec zq.four.Four) (len : Std.Usize) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some j =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← i1 + j
    let i3 ← params.DEGREE / len
    let i4 ← j * i3
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.four.Four)
        roots i4
    let s1 ← ring.butterfly s i2 len f
    let v1 := deref_mut_back1 s1
    let four1 := deref_mut_back v1
    ok (cont (iter1, four1))

/-- [glaze_lasting::ring::backward]: loop 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.backward_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (roots : alloc.vec.Vec zq.four.Four) (len : Std.Usize) (block : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.backward_loop0_loop1_loop0_loop0.body roots len
      block iter1 four1)
    (iter, four)

/-- [glaze_lasting::ring::backward]: loop body 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.backward_loop0_loop1_loop0.body
  (roots : alloc.vec.Vec zq.four.Four) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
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

/-- [glaze_lasting::ring::backward]: loop 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.backward_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (roots : alloc.vec.Vec zq.four.Four) (len : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, four1) => ring.backward_loop0_loop1_loop0.body roots len iter1
      four1)
    (iter, four)

/-- [glaze_lasting::ring::backward]: loop body 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.backward_loop0_loop1.body
  (roots : alloc.vec.Vec zq.four.Four)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (len : Std.Usize) :
  Result (ControlFlow ((moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
    × Std.Usize) (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  if len < params.DEGREE
  then
    let i ← 2#usize * len
    let i1 ← params.DEGREE / i
    let four1 ←
      ring.backward_loop0_loop1_loop0 { start := 0#usize, «end» := i1 } four
        roots len
    let len1 ← len * 2#usize
    ok (cont (four1, len1))
  else ok (done four)

/-- [glaze_lasting::ring::backward]: loop 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.backward_loop0_loop1
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (roots : alloc.vec.Vec zq.four.Four) (len : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (four1, len1) => ring.backward_loop0_loop1.body roots four1 len1)
    (four, len)

/-- [glaze_lasting::ring::backward]: loop body 5:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.backward_loop0_loop2.body
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (scales : alloc.vec.Vec zq.four.Four) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq)) (Slice
    zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) four
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.four.Four)
        v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.four.Four)
        scales i
    let f2 ← zq.four.Four.times f f1
    let i1 ← zq.four.LANES * params.DEGREE
    let i2 ← i1 * g
    let i3 ← i2 + i
    let x1 ← zq.four.Four.scatter f2 x i3 params.DEGREE
    ok (cont (iter1, x1))

/-- [glaze_lasting::ring::backward]: loop 5:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.backward_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (scales : alloc.vec.Vec zq.four.Four) (g : Std.Usize) :
  Result (Slice zq.Zq)
  := do
  loop
    (fun (iter1, x1) => ring.backward_loop0_loop2.body four scales g iter1 x1)
    (iter, x)

/-- [glaze_lasting::ring::backward]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.backward_loop0.body
  (roots : alloc.vec.Vec zq.four.Four) (scales : alloc.vec.Vec zq.four.Four)
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))) (Slice zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some g =>
    let four1 ←
      ring.backward_loop0_loop0 { start := 0#usize, «end» := params.DEGREE } x
        four g
    let four2 ← ring.backward_loop0_loop1 four1 roots 1#usize
    let x1 ←
      ring.backward_loop0_loop2 { start := 0#usize, «end» := params.DEGREE } x
        four2 scales g
    ok (cont (iter1, x1, four2))

/-- [glaze_lasting::ring::backward]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.backward_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (four : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (roots : alloc.vec.Vec zq.four.Four) (scales : alloc.vec.Vec zq.four.Four) :
  Result (Slice zq.Zq)
  := do
  loop
    (fun (iter1, x1, four1) => ring.backward_loop0.body roots scales iter1 x1
      four1)
    (iter, x, four)

/-- [glaze_lasting::ring::backward]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.backward (x : Slice zq.Zq) : Result (Slice zq.Zq) := do
  let back ← zq.Zq.from_big ring.OVER_PSI
  let v ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO
      params.DEGREE
  let four ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v
  let roots ← ring.powers zq.Zq.ONE back
  let z ← zq.Zq.from_big ring.OVER_N
  let scales ← ring.powers z back
  let i := Slice.len x
  let i1 ← zq.four.LANES * params.DEGREE
  let i2 ← core.num.Usize.div_ceil i i1
  ring.backward_loop0 { start := 0#usize, «end» := i2 } x four roots scales

/-- [glaze_lasting::ring::slots]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.slots_loop.body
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

/-- [glaze_lasting::ring::slots]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.slots_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => ring.slots_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::ring::slots]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.slots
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

/-- [glaze_lasting::ring::from_slots]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.from_slots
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

/-- [glaze_lasting::ring::functional]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.functional_loop.body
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
    let i1 ← i % params.DEGREE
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
        let i2 ← i + params.DEGREE
        let i3 ← i % params.DEGREE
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

/-- [glaze_lasting::ring::functional]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.functional_loop
  (iter : core.ops.range.Range Std.Usize)
  (u : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (n : moulin_core.field.Fp) (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => ring.functional_loop.body u n iter1 out1)
    (iter, out)

/-- [glaze_lasting::ring::functional]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.functional
  (w : Slice moulin_core.field.Fp) : Result (alloc.vec.Vec Std.I64) := do
  let u ← ring.from_slots w
  let i ← lift (UScalar.cast .U64 params.DEGREE)
  let n ← moulin_core.field.Fp.residue i
  let i1 := Slice.len w
  let out ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
  let i2 := Slice.len w
  ring.functional_loop { start := 0#usize, «end» := i2 } u n out

/-- [glaze_lasting::ring::flip]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.flip_loop.body
  (x : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i % params.DEGREE
    let z ←
      if i1 = 0#usize
      then Slice.index_usize x i
      else
        do
        let i2 ← i + params.DEGREE
        let i3 ← i % params.DEGREE
        let i4 ← 2#usize * i3
        let i5 ← i2 - i4
        let z1 ← Slice.index_usize x i5
        zq.Zq.Insts.CoreOpsArithNegZq.neg z1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) out
        i
    let out1 := index_mut_back z
    ok (cont (iter1, out1))

/-- [glaze_lasting::ring::flip]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.flip_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (out : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, out1) => ring.flip_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::ring::flip]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.flip (x : Slice zq.Zq) : Result (alloc.vec.Vec zq.Zq) := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i
  let i1 := Slice.len x
  ring.flip_loop { start := 0#usize, «end» := i1 } x out

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop body 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop0.body
  (store1 : Array Std.U8 64#usize) (sid : Array Std.U8 64#usize)
  (samples : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (starts : alloc.vec.Vec zq.many.Start) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.many.Start)) (alloc.vec.Vec zq.many.Start))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done starts)
  | some j =>
    if j < samples
    then
      let s ← lift (Array.to_slice store1)
      let s1 ← lift (Array.to_slice sid)
      let i ← lift (UScalar.cast .U16 j)
      let a ← lift (core.num.U16.to_le_bytes i)
      let s2 ← lift (Array.to_slice a)
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
      let s4 ← zq.many.Start.new none (Rust.toStr "glaze-lasting/vector") s s3
      let starts1 ← alloc.vec.Vec.push starts s4
      ok (cont (iter1, starts1))
    else ok (cont (iter1, starts))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : Array Std.U8 64#usize)
  (sid : Array Std.U8 64#usize) (samples : Std.Usize)
  (starts : alloc.vec.Vec zq.many.Start) :
  Result (alloc.vec.Vec zq.many.Start)
  := do
  loop
    (fun (iter1, starts1) => ring.Vectors.new_loop0_loop0.body store1 sid
      samples iter1 starts1)
    (iter, starts)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop body 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop1_loop0_loop0.body
  (samples : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (drawn : alloc.vec.Vec zq.Zq) (first : Std.Usize) (l : Std.Usize)
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (hat : alloc.vec.Vec zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.four.Four)) (alloc.vec.Vec zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some u =>
    let i ← l * size
    let i1 ← zq.four.LANES * rank
    let i2 ← i1 * g
    let i3 ← i + i2
    let «from» ← i3 + u
    let s := alloc.vec.Vec.deref drawn
    let f ← zq.four.Four.gather s «from» rank
    let i4 ← g * samples
    let i5 ← i4 + first
    let i6 ← i5 + l
    let i7 ← i6 * rank
    let i8 ← i7 + u
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) hat i8
    let hat1 := index_mut_back f
    ok (cont (iter1, hat1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (samples : Std.Usize)
  (rank : Std.Usize) (hat : alloc.vec.Vec zq.four.Four) (size : Std.Usize)
  (drawn : alloc.vec.Vec zq.Zq) (first : Std.Usize) (l : Std.Usize)
  (g : Std.Usize) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, hat1) => ring.Vectors.new_loop0_loop1_loop0_loop0.body samples
      rank size drawn first l g iter1 hat1)
    (iter, hat)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop body 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop1_loop0.body
  (samples : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (drawn : alloc.vec.Vec zq.Zq) (first : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (hat : alloc.vec.Vec zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.four.Four)) (alloc.vec.Vec zq.four.Four))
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

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (samples : Std.Usize)
  (rank : Std.Usize) (hat : alloc.vec.Vec zq.four.Four) (size : Std.Usize)
  (drawn : alloc.vec.Vec zq.Zq) (first : Std.Usize) (l : Std.Usize) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, hat1) => ring.Vectors.new_loop0_loop1_loop0.body samples rank
      size drawn first l iter1 hat1)
    (iter, hat)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop body 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop1.body
  (samples : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (drawn : alloc.vec.Vec zq.Zq) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (hat : alloc.vec.Vec zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.four.Four)) (alloc.vec.Vec zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some l =>
    let i ← params.DEGREE / zq.four.LANES
    let hat1 ←
      ring.Vectors.new_loop0_loop1_loop0 { start := 0#usize, «end» := i }
        samples rank hat size drawn first l
    ok (cont (iter1, hat1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.new_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (samples : Std.Usize)
  (rank : Std.Usize) (hat : alloc.vec.Vec zq.four.Four) (size : Std.Usize)
  (drawn : alloc.vec.Vec zq.Zq) (first : Std.Usize) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, hat1) => ring.Vectors.new_loop0_loop1.body samples rank size
      drawn first iter1 hat1)
    (iter, hat)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.new_loop0.body
  (store1 : Array Std.U8 64#usize) (sid : Array Std.U8 64#usize)
  (samples : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (hat : alloc.vec.Vec zq.four.Four)
  (drawn : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.four.Four) × (alloc.vec.Vec zq.Zq)) (alloc.vec.Vec zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some run =>
    let first ← lanes.LANES * run
    let starts := alloc.vec.Vec.with_capacity zq.many.Start lanes.LANES
    let i ← first + lanes.LANES
    let starts1 ←
      ring.Vectors.new_loop0_loop0 { start := first, «end» := i } store1 sid
        samples starts
    let s := alloc.vec.Vec.deref starts1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut drawn)
    let s2 ← zq.many.fill s size s1
    let i1 := alloc.vec.Vec.len starts1
    let drawn1 := deref_mut_back s2
    let hat1 ←
      ring.Vectors.new_loop0_loop1 { start := 0#usize, «end» := i1 } samples
        rank hat size drawn1 first
    ok (cont (iter1, hat1, drawn1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.new_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : Array Std.U8 64#usize)
  (sid : Array Std.U8 64#usize) (samples : Std.Usize) (rank : Std.Usize)
  (hat : alloc.vec.Vec zq.four.Four) (size : Std.Usize)
  (drawn : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, hat1, drawn1) => ring.Vectors.new_loop0.body store1 sid
      samples rank size iter1 hat1 drawn1)
    (iter, hat, drawn)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::new]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.Vectors.new
  (store1 : Array Std.U8 64#usize) (sid : Array Std.U8 64#usize)
  (samples : Std.Usize) (rank : Std.Usize) :
  Result ring.Vectors
  := do
  let i ← params.DEGREE / zq.four.LANES
  let i1 ← i * samples
  let i2 ← i1 * rank
  let hat ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO i2
  let size ← params.DEGREE * rank
  let i3 ← lanes.LANES * size
  let drawn ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i3
  let i4 ← core.num.Usize.div_ceil samples lanes.LANES
  let hat1 ←
    ring.Vectors.new_loop0 { start := 0#usize, «end» := i4 } store1 sid samples
      rank hat size drawn
  ok { samples, rank, hat := hat1 }

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::at]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.Vectors.at
  (self : ring.Vectors) (g : Std.Usize) (j : Std.Usize) :
  Result (Slice zq.four.Four)
  := do
  let i ← g * self.samples
  let i1 ← i + j
  let «from» ← i1 * self.rank
  let i2 ← «from» + self.rank
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.four.Four)
    self.hat { start := «from», «end» := i2 }

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::inner]: loop body 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.inner_loop0_loop0.body
  (x : Slice zq.Zq) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done here)
  | some u =>
    let i ← params.DEGREE * u
    let i1 ← zq.four.LANES * g
    let i2 ← i + i1
    let f ← zq.four.Four.at x i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) here
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) v u
    let v1 := index_mut_back f
    let here1 := deref_mut_back v1
    ok (cont (iter1, here1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::inner]: loop 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.inner_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, here1) => ring.Vectors.inner_loop0_loop0.body x g iter1 here1)
    (iter, here)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::inner]: loop body 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.inner_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec zq.four.Four)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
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
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) here
    let s1 := alloc.vec.Vec.deref v1
    let f ← zq.four.products s s1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let i2 ← params.DEGREE * j
    let i3 ← zq.four.LANES * g
    let i4 ← i2 + i3
    let s3 ← zq.four.Four.scatter f s2 i4 1#usize
    let v3 := deref_mut_back1 s3
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::inner]: loop 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.inner_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec zq.four.Four)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, out1) => ring.Vectors.inner_loop0_loop1.body i i1 v here g
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::inner]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.inner_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec zq.four.Four)
  (x : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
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

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::inner]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.inner_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec zq.four.Four) (x : Slice zq.Zq)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, out1, here1) => ring.Vectors.inner_loop0.body i i1 v x iter1
      out1 here1)
    (iter, out, here)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::inner]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.Vectors.inner
  (self : ring.Vectors) (x : Slice zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let i ← params.DEGREE * self.samples
  let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO
      self.rank
  let here ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v1
  let i1 ← params.DEGREE / zq.four.LANES
  ring.Vectors.inner_loop0 { start := 0#usize, «end» := i1 } self.samples
    self.rank self.hat x out here

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop body 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop0_loop0.body
  (t : Slice zq.Zq) (g : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.Usize)
    ((moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (here, «at»))
  | some v =>
    let i ← params.DEGREE * «at»
    let i1 ← zq.four.LANES * g
    let i2 ← i + i1
    let value ← zq.four.Four.at t i2
    let value1 ← if v = u
                 then ok value
                 else zq.four.Four.twice value
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) here
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) v1 «at»
    let at1 ← «at» + 1#usize
    let v2 := index_mut_back value1
    let here1 := deref_mut_back v2
    ok (cont (iter1, here1, at1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Slice zq.Zq)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) («at» : Std.Usize) (u : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.Usize)
  := do
  loop
    (fun (iter1, here1, at1) => ring.Vectors.quadratic_loop0_loop0_loop0.body t
      g u iter1 here1 at1)
    (iter, here, «at»)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop body 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop0.body
  (self : ring.Vectors) (t : Slice zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.Usize)
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done here)
  | some u =>
    let (here1, at1) ←
      ring.Vectors.quadratic_loop0_loop0_loop0
        { start := u, «end» := self.rank } t here g «at» u
    ok (cont (iter1, here1, at1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop0
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize)
  (t : Slice zq.Zq)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) («at» : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, here1, at1) => ring.Vectors.quadratic_loop0_loop0.body self t
      g iter1 here1 at1)
    (iter, here, «at»)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop body 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop1_loop0.body
  (self : ring.Vectors)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (a : Slice zq.four.Four) (iter : core.ops.range.Range Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) × Std.Usize)
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some u =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice zq.four.Four) a
        { start := u }
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) here
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        zq.four.Four) v { start := «at» }
    let f ← zq.four.products s s1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) rows
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) v1 u
    let i ← self.rank - u
    let at1 ← «at» + i
    let v2 := index_mut_back f
    let rows1 := deref_mut_back v2
    ok (cont (iter1, rows1, at1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop 4:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop1_loop0
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (a : Slice zq.four.Four) («at» : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  := do
  loop
    (fun (iter1, rows1, at1) => ring.Vectors.quadratic_loop0_loop1_loop0.body
      self here a iter1 rows1 at1)
    (iter, rows, «at»)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop body 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop1.body
  (self : ring.Vectors) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec zq.four.Four)
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    ((moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, rows))
  | some j =>
    let a ← ring.Vectors.at { samples := i, rank := i1, hat := v } g j
    let rows1 ←
      ring.Vectors.quadratic_loop0_loop1_loop0 self
        { start := 0#usize, «end» := self.rank } here rows a 0#usize
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) rows1
    let s := alloc.vec.Vec.deref v1
    let f ← zq.four.products a s
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let i2 ← params.DEGREE * j
    let i3 ← zq.four.LANES * g
    let i4 ← i2 + i3
    let s2 ← zq.four.Four.scatter f s1 i4 1#usize
    let v3 := deref_mut_back1 s2
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1, rows1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0_loop1
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec zq.four.Four)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (g : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
  := do
  loop
    (fun (iter1, out1, rows1) => ring.Vectors.quadratic_loop0_loop1.body self i
      i1 v here g iter1 out1 rows1)
    (iter, out, rows)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0.body
  (self : ring.Vectors) (i : Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec zq.four.Four) (t : Slice zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let here1 ←
      ring.Vectors.quadratic_loop0_loop0 self
        { start := 0#usize, «end» := self.rank } t here g 0#usize
    let (out1, rows1) ←
      ring.Vectors.quadratic_loop0_loop1 self { start := 0#usize, «end» := i }
        i k v out here1 rows g
    ok (cont (iter1, out1, here1, rows1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.quadratic_loop0
  (self : ring.Vectors) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (k : Std.Usize) (v : alloc.vec.Vec zq.four.Four) (t : Slice zq.Zq)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (here : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (rows : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, out1, here1, rows1) => ring.Vectors.quadratic_loop0.body self
      i k v t iter1 out1 here1 rows1)
    (iter, out, here, rows)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::quadratic]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.Vectors.quadratic
  (self : ring.Vectors) (t : Slice zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let i ← params.DEGREE * self.samples
  let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← self.rank + 1#usize
  let i2 ← self.rank * i1
  let i3 ← i2 / 2#usize
  let v1 ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO i3
  let here ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO
      self.rank
  let rows ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v2
  let i4 ← params.DEGREE / zq.four.LANES
  ring.Vectors.quadratic_loop0 self { start := 0#usize, «end» := i4 }
    self.samples self.rank self.hat t out here rows

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop body 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0_loop0.body
  (turned : alloc.vec.Vec zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (here : alloc.vec.Vec zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.four.Four)) (alloc.vec.Vec zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done here)
  | some j =>
    let s := alloc.vec.Vec.deref turned
    let i ← params.DEGREE * j
    let i1 ← zq.four.LANES * g
    let i2 ← i + i1
    let f ← zq.four.Four.at s i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) here j
    let here1 := index_mut_back f
    ok (cont (iter1, here1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop 1:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (turned : alloc.vec.Vec zq.Zq)
  (here : alloc.vec.Vec zq.four.Four) (g : Std.Usize) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, here1) => ring.Vectors.adjoint_loop0_loop0.body turned g iter1
      here1)
    (iter, here)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop body 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0_loop1_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec zq.four.Four)
  (here : alloc.vec.Vec zq.four.Four) (g : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : zq.four.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums)
    zq.four.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.four.Four)
        here j
    let s ← ring.Vectors.at { samples := i, rank := i1, hat := v } g j
    let f1 ← Slice.index_usize s u
    let sums1 ← zq.four.Sums.add_product sums f f1
    ok (cont (iter1, sums1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop 3:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec zq.four.Four) (here : alloc.vec.Vec zq.four.Four)
  (g : Std.Usize) (u : Std.Usize) (sums : zq.four.Sums) :
  Result zq.four.Sums
  := do
  loop
    (fun (iter1, sums1) => ring.Vectors.adjoint_loop0_loop1_loop0.body i i1 v
      here g u iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop body 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec zq.four.Four)
  (here : alloc.vec.Vec zq.four.Four) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let sums ←
      ring.Vectors.adjoint_loop0_loop1_loop0 { start := 0#usize, «end» := i } i
        i1 v here g u zq.four.Sums.ZERO
    let f ← zq.four.Sums.reduce sums
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i2 ← params.DEGREE * u
    let i3 ← zq.four.LANES * g
    let i4 ← i2 + i3
    let s1 ← zq.four.Four.scatter f s i4 1#usize
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop 2:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec zq.four.Four) (out : alloc.vec.Vec zq.Zq)
  (here : alloc.vec.Vec zq.four.Four) (g : Std.Usize) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, out1) => ring.Vectors.adjoint_loop0_loop1.body i i1 v here g
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec zq.four.Four)
  (turned : alloc.vec.Vec zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec zq.Zq) (here : alloc.vec.Vec zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec zq.Zq)
    × (alloc.vec.Vec zq.four.Four)) (alloc.vec.Vec zq.Zq))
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

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.Vectors.adjoint_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec zq.four.Four) (turned : alloc.vec.Vec zq.Zq)
  (out : alloc.vec.Vec zq.Zq) (here : alloc.vec.Vec zq.four.Four) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, out1, here1) => ring.Vectors.adjoint_loop0.body i i1 v turned
      iter1 out1 here1)
    (iter, out, here)

/-- [glaze_lasting::ring::{glaze_lasting::ring::Vectors}::adjoint]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.Vectors.adjoint
  (self : ring.Vectors) (weights : Slice zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  let turned ← ring.flip weights
  let i ← params.DEGREE * self.rank
  let out ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i
  let here ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO
      self.samples
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut turned)
  let s1 ← ring.forward s
  let i1 ← params.DEGREE / zq.four.LANES
  let turned1 := deref_mut_back s1
  let out1 ←
    ring.Vectors.adjoint_loop0 { start := 0#usize, «end» := i1 } self.samples
      self.rank self.hat turned1 out here
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out1)
  let s3 ← ring.backward s2
  let out2 := deref_mut_back1 s3
  let s4 := alloc.vec.Vec.deref out2
  ring.flip s4

/-- [glaze_lasting::ring::top_bits]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.top_bits (x : zq.Zq) (bits : Std.U32) : Result Std.U64 := do
  let z ← zq.Zq.from_big ring.OVER_P
  let z1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul x z
  let i ← zq.Zq.value z1
  let i1 ← bits + 1#u32
  let i2 ← moulin_mpc.ring.int192.I192.shl i i1
  let i3 ← zq.Q
  let whole ← moulin_mpc.ring.int192.I192.add i2 i3
  let i4 ← moulin_mpc.ring.int192.I192.shr whole 133#u32
  let estimate ← Array.index_usize i4 0#usize
  let i5 ← lift (core.num.U64.wrapping_add estimate 1#u64)
  let i6 ← i5 <<< 1#i32
  let i7 ← zq.Q
  let i8 ← moulin_mpc.ring.int192.I192.mul_u64 i7 i6
  let rest ← moulin_mpc.ring.int192.I192.sub whole i8
  let i9 ← lift (core.num.U64.wrapping_add estimate 1#u64)
  let i10 ← moulin_mpc.ring.int192.I192.sign rest
  let i11 ← core.hint.black_box i10
  let i12 ← lift (core.num.U64.wrapping_add i9 i11)
  let i13 ← 1#u64 <<< bits
  let i14 ← i13 - 1#u64
  ok (i12 &&& i14)

/-- [glaze_lasting::ring::decode]: loop body 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.ring.decode_loop.body
  (sums : Slice Std.U64) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← moulin_core.field.P
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Slice.index_usize sums i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 * i4
    let i6 ← bits - 1#u32
    let i7 ← 1#u128 <<< i6
    let i8 ← i5 + i7
    let rounded ← i8 >>> bits
    let f ← moulin_core.field.Fp.reduce_wide rounded
    let f1 ← ring.MINUS_Q
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [glaze_lasting::ring::decode]: loop 0:
    Source: 'glaze/lasting/src/ring.rs' -/
@[rust_loop]
def _root_.glaze_lasting.ring.decode_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (bits : Std.U32) (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => ring.decode_loop.body sums bits iter1 out1)
    (iter, out)

/-- [glaze_lasting::ring::decode]:
    Source: 'glaze/lasting/src/ring.rs' -/
def _root_.glaze_lasting.ring.decode
  (sums : Slice Std.U64) (bits : Std.U32) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let i := Slice.len sums
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let i1 := Slice.len sums
  let out1 ← ring.decode_loop { start := 0#usize, «end» := i1 } sums bits out
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s1 ← moulin_core.ntt.forward_each s
  ok (deref_mut_back s1)

end glaze_lasting
