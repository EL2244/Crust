-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.RingMod
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::ring::ntt::LOG_N]
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.ring.ntt.LOG_N : Std.U32 := 14#u32

/-- [moulin_mpc::ring::ntt::reversed]: loop body 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.reversed_loop.body
  (reversed : Std.Usize) (rest : Std.Usize) (i : Std.U32) :
  Result (ControlFlow (Std.Usize × Std.Usize × Std.U32) Std.Usize)
  := do
  if i < ring.ntt.LOG_N
  then
    let i1 ← 2#usize * reversed
    let i2 ← rest % 2#usize
    let reversed1 ← i1 + i2
    let rest1 ← rest / 2#usize
    let i3 ← i + 1#u32
    ok (cont (reversed1, rest1, i3))
  else ok (done reversed)

/-- [moulin_mpc::ring::ntt::reversed]: loop 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.reversed_loop
  (reversed : Std.Usize) (rest : Std.Usize) (i : Std.U32) :
  Result Std.Usize
  := do
  loop
    (fun (reversed1, rest1, i1) => ring.ntt.reversed_loop.body reversed1 rest1
      i1)
    (reversed, rest, i)

/-- [moulin_mpc::ring::ntt::reversed]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.ntt.reversed (k : Std.Usize) : Result Std.Usize := do
  ring.ntt.reversed_loop 0#usize k 0#u32

/-- [moulin_mpc::ring::ntt::quotient]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.quotient (w : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 w)
  let i1 ← i <<< 64#i32
  let i2 ← lift (UScalar.cast .U128 p)
  let i3 ← i1 / i2
  ok (UScalar.cast .U64 i3)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::new]: loop body 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.new_loop0.body
  (prime : Std.U64) (psi : Std.U64) (roots : Array Std.U64 16384#usize)
  (quotients : Array Std.U64 16384#usize) (power : Std.U64) (e : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 16384#usize) × (Array Std.U64
    16384#usize) × Std.U64 × Std.Usize) ((Array Std.U64 16384#usize) × (Array
    Std.U64 16384#usize) × Std.U64))
  := do
  if e < ring.N
  then
    let i ← ring.ntt.reversed e
    let a ← Array.update roots i power
    let i1 ← ring.ntt.quotient power prime
    let i2 ← ring.ntt.reversed e
    let a1 ← Array.update quotients i2 i1
    let i3 ← lift (UScalar.cast .U128 power)
    let i4 ← lift (UScalar.cast .U128 psi)
    let i5 ← i3 * i4
    let i6 ← lift (UScalar.cast .U128 prime)
    let i7 ← i5 % i6
    let power1 ← lift (UScalar.cast .U64 i7)
    let e1 ← e + 1#usize
    ok (cont (a, a1, power1, e1))
  else ok (done (roots, quotients, power))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::new]: loop 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.new_loop0
  (prime : Std.U64) (psi : Std.U64) (roots : Array Std.U64 16384#usize)
  (quotients : Array Std.U64 16384#usize) (power : Std.U64) (e : Std.Usize) :
  Result ((Array Std.U64 16384#usize) × (Array Std.U64 16384#usize) × Std.U64)
  := do
  loop
    (fun (roots1, quotients1, power1, e1) => ring.ntt.Ntt.new_loop0.body prime
      psi roots1 quotients1 power1 e1)
    (roots, quotients, power, e)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::new]: loop body 1:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.new_loop1.body
  (prime : Std.U64) (inverse : Std.U64) (i : Std.I32) :
  Result (ControlFlow (Std.U64 × Std.I32) Std.U64)
  := do
  if i < 5#i32
  then
    let i1 ← lift (core.num.U64.wrapping_mul prime inverse)
    let i2 ← lift (core.num.U64.wrapping_sub 2#u64 i1)
    let inverse1 ← lift (core.num.U64.wrapping_mul inverse i2)
    let i3 ← i + 1#i32
    ok (cont (inverse1, i3))
  else ok (done inverse)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::new]: loop 1:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.new_loop1
  (prime : Std.U64) (inverse : Std.U64) (i : Std.I32) : Result Std.U64 := do
  loop
    (fun (inverse1, i1) => ring.ntt.Ntt.new_loop1.body prime inverse1 i1)
    (inverse, i)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::new]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.Ntt.new
  (prime : Std.U64) (psi : Std.U64) : Result ring.ntt.Ntt := do
  let i ← 1#u64 <<< 61#i32
  massert (prime < i)
  let i1 ← lift (UScalar.cast .U64 ring.N)
  let i2 ← 2#u64 * i1
  let i3 ← prime % i2
  massert (i3 = 1#u64)
  let roots := Array.repeat 16384#usize 0#u64
  let quotients := Array.repeat 16384#usize 0#u64
  let (roots1, quotients1, power) ←
    ring.ntt.Ntt.new_loop0 prime psi roots quotients 1#u64 0#usize
  let i4 ← prime - 1#u64
  massert (power = i4)
  let inverse ← ring.ntt.Ntt.new_loop1 prime prime 0#i32
  ok { prime, inverse, roots := roots1, quotients := quotients1 }

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::three]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.Ntt.three
  (self : ring.ntt.Ntt) (k : Std.Usize) (k0 : Std.Usize) (k1 : Std.Usize) :
  Result (Array Std.U64 6#usize)
  := do
  let i ← Array.index_usize self.roots k
  let i1 ← Array.index_usize self.quotients k
  let i2 ← Array.index_usize self.roots k0
  let i3 ← Array.index_usize self.quotients k0
  let i4 ← Array.index_usize self.roots k1
  let i5 ← Array.index_usize self.quotients k1
  ok (Array.make 6#usize [ i, i1, i2, i3, i4, i5 ])

/-- [moulin_mpc::ring::ntt::high]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.high (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let i2 ← lift (core.num.U128.wrapping_mul i i1)
  let i3 ← i2 >>> 64#i32
  ok (UScalar.cast .U64 i3)

/-- [moulin_mpc::ring::ntt::times]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.times
  (a : Std.U64) (w : Std.U64) (quotient : Std.U64) (p : Std.U64) :
  Result Std.U64
  := do
  let i ← lift (core.num.U64.wrapping_mul a w)
  let i1 ← ring.ntt.high a quotient
  let i2 ← lift (core.num.U64.wrapping_mul i1 p)
  ok (core.num.U64.wrapping_sub i i2)

/-- [moulin_mpc::ring::ntt::less]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.less (x : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let y ← lift (core.num.U64.wrapping_sub x m)
  let i ← lift (UScalar.hcast .I64 y)
  let i1 ← i >>> 63#i32
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← lift (m &&& i2)
  ok (core.num.U64.wrapping_add y i3)

/-- [moulin_mpc::ring::ntt::join]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.join
  (x : Array Std.U64 4#usize) (w : Array Std.U64 6#usize) (p : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let y0 ← lift (core.num.U64.wrapping_add i i1)
  let i2 ← Array.index_usize x 2#usize
  let i3 ← Array.index_usize x 3#usize
  let y2 ← lift (core.num.U64.wrapping_add i2 i3)
  let i4 ← Array.index_usize x 1#usize
  let i5 ← 2#u64 * p
  let i6 ← lift (core.num.U64.wrapping_add i4 i5)
  let i7 ← Array.index_usize x 0#usize
  let i8 ← lift (core.num.U64.wrapping_sub i6 i7)
  let i9 ← Array.index_usize w 2#usize
  let i10 ← Array.index_usize w 3#usize
  let y1 ← ring.ntt.times i8 i9 i10 p
  let i11 ← Array.index_usize x 3#usize
  let i12 ← 2#u64 * p
  let i13 ← lift (core.num.U64.wrapping_add i11 i12)
  let i14 ← Array.index_usize x 2#usize
  let i15 ← lift (core.num.U64.wrapping_sub i13 i14)
  let i16 ← Array.index_usize w 4#usize
  let i17 ← Array.index_usize w 5#usize
  let y3 ← ring.ntt.times i15 i16 i17 p
  let i18 ← lift (core.num.U64.wrapping_add y0 y2)
  let i19 ← 4#u64 * p
  let i20 ← ring.ntt.less i18 i19
  let i21 ← 2#u64 * p
  let z0 ← ring.ntt.less i20 i21
  let i22 ← lift (core.num.U64.wrapping_add y1 y3)
  let i23 ← 2#u64 * p
  let z1 ← ring.ntt.less i22 i23
  let i24 ← 4#u64 * p
  let i25 ← lift (core.num.U64.wrapping_add y2 i24)
  let i26 ← lift (core.num.U64.wrapping_sub i25 y0)
  let i27 ← Array.index_usize w 0#usize
  let i28 ← Array.index_usize w 1#usize
  let z2 ← ring.ntt.times i26 i27 i28 p
  let i29 ← 2#u64 * p
  let i30 ← lift (core.num.U64.wrapping_add y3 i29)
  let i31 ← lift (core.num.U64.wrapping_sub i30 y1)
  let i32 ← Array.index_usize w 0#usize
  let i33 ← Array.index_usize w 1#usize
  let i34 ← ring.ntt.times i31 i32 i33 p
  ok (Array.make 4#usize [ z0, z1, z2, i34 ])

/-- [moulin_mpc::ring::ntt::join_block]: loop body 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.join_block_loop.body
  (w : Array Std.U64 6#usize) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x0 : Slice Std.U64)
  (x1 : Slice Std.U64) (x2 : Slice Std.U64) (x3 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64) × (Slice Std.U64) × (Slice Std.U64)) ((Slice Std.U64) ×
    (Slice Std.U64) × (Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x0, x1, x2, x3))
  | some i =>
    let i1 ← Slice.index_usize x0 i
    let i2 ← Slice.index_usize x1 i
    let i3 ← Slice.index_usize x2 i
    let i4 ← Slice.index_usize x3 i
    let a ← ring.ntt.join (Array.make 4#usize [ i1, i2, i3, i4 ]) w p
    let i5 ← Array.index_usize a 0#usize
    let i6 ← Array.index_usize a 1#usize
    let i7 ← Array.index_usize a 2#usize
    let i8 ← Array.index_usize a 3#usize
    let s ← Slice.update x0 i i5
    let s1 ← Slice.update x1 i i6
    let s2 ← Slice.update x2 i i7
    let s3 ← Slice.update x3 i i8
    ok (cont (iter1, s, s1, s2, s3))

/-- [moulin_mpc::ring::ntt::join_block]: loop 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.join_block_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U64 6#usize)
  (p : Std.U64) (x0 : Slice Std.U64) (x1 : Slice Std.U64) (x2 : Slice Std.U64)
  (x3 : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64) × (Slice Std.U64) × (Slice
    Std.U64))
  := do
  loop
    (fun (iter1, x01, x11, x21, x31) => ring.ntt.join_block_loop.body w p iter1
      x01 x11 x21 x31)
    (iter, x0, x1, x2, x3)

/-- [moulin_mpc::ring::ntt::join_block]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.join_block
  (block : Slice Std.U64) (w : Array Std.U64 6#usize) (p : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len block
  let quarter ← i / 4#usize
  let i1 ← 2#usize * quarter
  let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut block i1
  let ((x0, x1), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut low quarter
  let i2 ← 2#usize * quarter
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) high
      { «end» := i2 }
  let ((x2, x3), split_at_mut_back2) ← core.slice.Slice.split_at_mut s quarter
  let (x01, x11, x21, x31) ←
    ring.ntt.join_block_loop { start := 0#usize, «end» := quarter } w p x0 x1
      x2 x3
  let low1 := split_at_mut_back1 (x01, x11)
  let s1 := split_at_mut_back2 (x21, x31)
  let high1 := index_mut_back s1
  ok (split_at_mut_back (low1, high1))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop body 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop0.body
  (self : ring.ntt.Ntt) (p : Std.U64) (i : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (blocks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a2 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a2)
  | some b =>
    let i1 ← 2#usize * blocks
    let i2 ← i1 - 1#usize
    let k ← i2 - b
    let i3 ← 4#usize * b
    let i4 ← 4#usize * b
    let i5 ← i4 + 4#usize
    let (x, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) a2
        { start := i3, «end» := i5 }
    let i6 ← Slice.index_usize x 0#usize
    let i7 ← Slice.index_usize x 1#usize
    let i8 ← Slice.index_usize x 2#usize
    let i9 ← Slice.index_usize x 3#usize
    let i10 ← 2#usize * k
    let i11 ← i10 + 1#usize
    let i12 ← 2#usize * k
    let a3 ←
      ring.ntt.Ntt.three
        { prime := p, inverse := i, roots := a, quotients := a1 } k i11 i12
    let z ← ring.ntt.join (Array.make 4#usize [ i6, i7, i8, i9 ]) a3 self.prime
    let s ← lift (Array.to_slice z)
    let x1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 x s
    let a4 := index_mut_back x1
    ok (cont (iter1, a4))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop0
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize) (p : Std.U64)
  (i : Std.U64) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (a2 : Slice Std.U64) (blocks : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a3) => ring.ntt.Ntt.backward_loop0.body self p i a a1 blocks
      iter1 a3)
    (iter, a2)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop body 2:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop1_loop0.body
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (blocks : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a2 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a2)
  | some b =>
    let i2 ← 2#usize * blocks
    let i3 ← i2 - 1#usize
    let k ← i3 - b
    let i4 ← size * b
    let i5 ← b + 1#usize
    let i6 ← size * i5
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) a2
        { start := i4, «end» := i6 }
    let i7 ← 2#usize * k
    let i8 ← i7 + 1#usize
    let i9 ← 2#usize * k
    let a3 ←
      ring.ntt.Ntt.three
        { prime := i, inverse := i1, roots := a, quotients := a1 } k i8 i9
    let s1 ← ring.ntt.join_block s a3 self.prime
    let a4 := index_mut_back s1
    ok (cont (iter1, a4))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop 2:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop1_loop0
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (i1 : Std.U64) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (a2 : Slice Std.U64) (blocks : Std.Usize)
  (size : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a3) => ring.ntt.Ntt.backward_loop1_loop0.body self i i1 a a1
      blocks size iter1 a3)
    (iter, a2)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop body 1:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop1.body
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (d : Std.Usize) (a2 : Slice Std.U64) (blocks : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) (Slice Std.U64))
  := do
  if blocks >= 1#usize
  then
    let size ← d / blocks
    let a3 ←
      ring.ntt.Ntt.backward_loop1_loop0 self
        { start := 0#usize, «end» := blocks } i i1 a a1 a2 blocks size
    let blocks1 ← blocks / 4#usize
    ok (cont (a3, blocks1))
  else ok (done a2)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop 1:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop1
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (a2 : Slice Std.U64) (d : Std.Usize) (blocks : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (a3, blocks1) => ring.ntt.Ntt.backward_loop1.body self i i1 a a1 d a3
      blocks1)
    (a2, blocks)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop body 3:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop2.body
  (self : ring.ntt.Ntt) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Slice.index_usize high i
    let i2 ← 2#u64 * self.prime
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let i4 ← Slice.index_usize low i
    let t ← lift (core.num.U64.wrapping_sub i3 i4)
    let i5 ← Slice.index_usize low i
    let i6 ← Slice.index_usize high i
    let i7 ← lift (core.num.U64.wrapping_add i5 i6)
    let i8 ← 2#u64 * self.prime
    let i9 ← ring.ntt.less i7 i8
    let s ← Slice.update low i i9
    let i10 ← Array.index_usize a 1#usize
    let i11 ← Array.index_usize a1 1#usize
    let i12 ← ring.ntt.times t i10 i11 self.prime
    let s1 ← Slice.update high i i12
    ok (cont (iter1, s, s1))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]: loop 3:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.backward_loop2
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => ring.ntt.Ntt.backward_loop2.body self a a1
      iter1 low1 high1)
    (iter, low, high)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::backward]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.Ntt.backward
  (self : ring.ntt.Ntt) (a : Slice Std.U64) : Result (Slice Std.U64) := do
  let d := Slice.len a
  let b ← core.num.Usize.is_power_of_two d
  massert b
  massert (d >= 4#usize)
  massert (d <= ring.N)
  let blocks ← d / 4#usize
  let a1 ←
    ring.ntt.Ntt.backward_loop0 self { start := 0#usize, «end» := blocks }
      self.prime self.inverse self.roots self.quotients a blocks
  let blocks1 ← blocks / 4#usize
  let a2 ←
    ring.ntt.Ntt.backward_loop1 self self.prime self.inverse self.roots
      self.quotients a1 d blocks1
  let i ← core.num.Usize.ilog2 d
  let i1 ← i % 2#u32
  if i1 = 1#u32
  then
    let i2 ← d / 2#usize
    let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut a2 i2
    let i3 := Slice.len low
    let (low1, high1) ←
      ring.ntt.Ntt.backward_loop2 self { start := 0#usize, «end» := i3 }
        self.roots self.quotients low high
    ok (split_at_mut_back (low1, high1))
  else ok a2

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::scale]: loop body 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.scale_loop.body
  (self : ring.ntt.Ntt) (factor : Std.U64) (q : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← ring.ntt.times i1 factor q self.prime
    let i3 ← ring.ntt.less i2 self.prime
    let s ← Slice.update a i i3
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::scale]: loop 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.scale_loop
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) (factor : Std.U64) (q : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => ring.ntt.Ntt.scale_loop.body self factor q iter1 a1)
    (iter, a)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::scale]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.Ntt.scale
  (self : ring.ntt.Ntt) (a : Slice Std.U64) (factor : Std.U64) :
  Result (Slice Std.U64)
  := do
  let q ← ring.ntt.quotient factor self.prime
  let i := Slice.len a
  ring.ntt.Ntt.scale_loop self { start := 0#usize, «end» := i } a factor q

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::add]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.Ntt.add
  (self : ring.ntt.Ntt) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_add a b)
  ring.ntt.less i self.prime

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::reduce]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.Ntt.reduce
  (self : ring.ntt.Ntt) (x : Std.U128) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 x)
  let m ← lift (core.num.U64.wrapping_mul i self.inverse)
  let i1 ← x >>> 64#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← lift (core.num.U64.wrapping_add i2 self.prime)
  let i4 ← ring.ntt.high m self.prime
  let t ← lift (core.num.U64.wrapping_sub i3 i4)
  let i5 ← 2#u64 * self.prime
  let i6 ← ring.ntt.less t i5
  ring.ntt.less i6 self.prime

/-- [moulin_mpc::ring::ntt::split]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.split
  (x : Array Std.U64 4#usize) (w : Array Std.U64 6#usize) (p : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize x 0#usize
  let i1 ← 4#u64 * p
  let x0 ← ring.ntt.less i i1
  let i2 ← Array.index_usize x 1#usize
  let i3 ← 4#u64 * p
  let x1 ← ring.ntt.less i2 i3
  let i4 ← Array.index_usize x 2#usize
  let i5 ← Array.index_usize w 0#usize
  let i6 ← Array.index_usize w 1#usize
  let t2 ← ring.ntt.times i4 i5 i6 p
  let i7 ← Array.index_usize x 3#usize
  let i8 ← Array.index_usize w 0#usize
  let i9 ← Array.index_usize w 1#usize
  let t3 ← ring.ntt.times i7 i8 i9 p
  let y0 ← lift (core.num.U64.wrapping_add x0 t2)
  let i10 ← 2#u64 * p
  let i11 ← lift (core.num.U64.wrapping_add x0 i10)
  let y2 ← lift (core.num.U64.wrapping_sub i11 t2)
  let y1 ← lift (core.num.U64.wrapping_add x1 t3)
  let i12 ← 2#u64 * p
  let i13 ← lift (core.num.U64.wrapping_add x1 i12)
  let y3 ← lift (core.num.U64.wrapping_sub i13 t3)
  let i14 ← Array.index_usize w 2#usize
  let i15 ← Array.index_usize w 3#usize
  let t1 ← ring.ntt.times y1 i14 i15 p
  let i16 ← Array.index_usize w 4#usize
  let i17 ← Array.index_usize w 5#usize
  let t31 ← ring.ntt.times y3 i16 i17 p
  let i18 ← 2#u64 * p
  let i19 ← lift (core.num.U64.wrapping_add y0 i18)
  let z1 ← lift (core.num.U64.wrapping_sub i19 t1)
  let i20 ← 2#u64 * p
  let i21 ← lift (core.num.U64.wrapping_add y2 i20)
  let z3 ← lift (core.num.U64.wrapping_sub i21 t31)
  let i22 ← lift (core.num.U64.wrapping_add y0 t1)
  let i23 ← lift (core.num.U64.wrapping_add y2 t31)
  ok (Array.make 4#usize [ i22, z1, i23, z3 ])

/-- [moulin_mpc::ring::ntt::split_block]: loop body 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.split_block_loop.body
  (w : Array Std.U64 6#usize) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x0 : Slice Std.U64)
  (x1 : Slice Std.U64) (x2 : Slice Std.U64) (x3 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64) × (Slice Std.U64) × (Slice Std.U64)) ((Slice Std.U64) ×
    (Slice Std.U64) × (Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x0, x1, x2, x3))
  | some i =>
    let i1 ← Slice.index_usize x0 i
    let i2 ← Slice.index_usize x1 i
    let i3 ← Slice.index_usize x2 i
    let i4 ← Slice.index_usize x3 i
    let a ← ring.ntt.split (Array.make 4#usize [ i1, i2, i3, i4 ]) w p
    let i5 ← Array.index_usize a 0#usize
    let i6 ← Array.index_usize a 1#usize
    let i7 ← Array.index_usize a 2#usize
    let i8 ← Array.index_usize a 3#usize
    let s ← Slice.update x0 i i5
    let s1 ← Slice.update x1 i i6
    let s2 ← Slice.update x2 i i7
    let s3 ← Slice.update x3 i i8
    ok (cont (iter1, s, s1, s2, s3))

/-- [moulin_mpc::ring::ntt::split_block]: loop 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.split_block_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U64 6#usize)
  (p : Std.U64) (x0 : Slice Std.U64) (x1 : Slice Std.U64) (x2 : Slice Std.U64)
  (x3 : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64) × (Slice Std.U64) × (Slice
    Std.U64))
  := do
  loop
    (fun (iter1, x01, x11, x21, x31) => ring.ntt.split_block_loop.body w p
      iter1 x01 x11 x21 x31)
    (iter, x0, x1, x2, x3)

/-- [moulin_mpc::ring::ntt::split_block]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.split_block
  (block : Slice Std.U64) (w : Array Std.U64 6#usize) (p : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len block
  let quarter ← i / 4#usize
  let i1 ← 2#usize * quarter
  let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut block i1
  let ((x0, x1), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut low quarter
  let i2 ← 2#usize * quarter
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) high
      { «end» := i2 }
  let ((x2, x3), split_at_mut_back2) ← core.slice.Slice.split_at_mut s quarter
  let (x01, x11, x21, x31) ←
    ring.ntt.split_block_loop { start := 0#usize, «end» := quarter } w p x0 x1
      x2 x3
  let low1 := split_at_mut_back1 (x01, x11)
  let s1 := split_at_mut_back2 (x21, x31)
  let high1 := index_mut_back s1
  ok (split_at_mut_back (low1, high1))

/-- [moulin_mpc::ring::ntt::least]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.least (x : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let i ← 4#u64 * p
  let i1 ← ring.ntt.less x i
  let i2 ← 2#u64 * p
  let i3 ← ring.ntt.less i1 i2
  ring.ntt.less i3 p

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop0.body
  (self : ring.ntt.Ntt) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Slice.index_usize high i
    let i2 ← Array.index_usize a 1#usize
    let i3 ← Array.index_usize a1 1#usize
    let t ← ring.ntt.times i1 i2 i3 self.prime
    let i4 ← Slice.index_usize low i
    let i5 ← 2#u64 * self.prime
    let i6 ← lift (core.num.U64.wrapping_add i4 i5)
    let i7 ← lift (core.num.U64.wrapping_sub i6 t)
    let s ← Slice.update high i i7
    let i8 ← Slice.index_usize low i
    let i9 ← lift (core.num.U64.wrapping_add i8 t)
    let s1 ← Slice.update low i i9
    ok (cont (iter1, s1, s))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 0:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop0
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => ring.ntt.Ntt.forward_loop0.body self a a1
      iter1 low1 high1)
    (iter, low, high)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 2:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop1_loop0.body
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (blocks : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a2 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a2)
  | some b =>
    let k ← blocks + b
    let i2 ← size * b
    let i3 ← b + 1#usize
    let i4 ← size * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) a2
        { start := i2, «end» := i4 }
    let i5 ← 2#usize * k
    let i6 ← 2#usize * k
    let i7 ← i6 + 1#usize
    let a3 ←
      ring.ntt.Ntt.three
        { prime := i, inverse := i1, roots := a, quotients := a1 } k i5 i7
    let s1 ← ring.ntt.split_block s a3 self.prime
    let a4 := index_mut_back s1
    ok (cont (iter1, a4))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 2:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop1_loop0
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (i1 : Std.U64) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (a2 : Slice Std.U64) (blocks : Std.Usize)
  (size : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a3) => ring.ntt.Ntt.forward_loop1_loop0.body self i i1 a a1
      blocks size iter1 a3)
    (iter, a2)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 1:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop1.body
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (d : Std.Usize) (len : Std.Usize) (a2 : Slice Std.U64) (blocks : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) ((Slice Std.U64) ×
    Std.Usize))
  := do
  if blocks < d
  then
    let i2 ← 4#usize * blocks
    if i2 < len
    then
      let size ← len / blocks
      let a3 ←
        ring.ntt.Ntt.forward_loop1_loop0 self
          { start := 0#usize, «end» := blocks } i i1 a a1 a2 blocks size
      let blocks1 ← blocks * 4#usize
      ok (cont (a3, blocks1))
    else ok (done (a2, blocks))
  else ok (done (a2, blocks))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 1:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop1
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (a2 : Slice Std.U64) (d : Std.Usize) (len : Std.Usize) (blocks : Std.Usize) :
  Result ((Slice Std.U64) × Std.Usize)
  := do
  loop
    (fun (a3, blocks1) => ring.ntt.Ntt.forward_loop1.body self i i1 a a1 d len
      a3 blocks1)
    (a2, blocks)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 3:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop2.body
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (blocks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a2 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a2)
  | some b =>
    let k ← blocks + b
    let i2 ← 4#usize * b
    let i3 ← 4#usize * b
    let i4 ← i3 + 4#usize
    let (x, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) a2
        { start := i2, «end» := i4 }
    let i5 ← Slice.index_usize x 0#usize
    let i6 ← Slice.index_usize x 1#usize
    let i7 ← Slice.index_usize x 2#usize
    let i8 ← Slice.index_usize x 3#usize
    let i9 ← 2#usize * k
    let i10 ← 2#usize * k
    let i11 ← i10 + 1#usize
    let a3 ←
      ring.ntt.Ntt.three
        { prime := i, inverse := i1, roots := a, quotients := a1 } k i9 i11
    let z ←
      ring.ntt.split (Array.make 4#usize [ i5, i6, i7, i8 ]) a3 self.prime
    let i12 ← Array.index_usize z 0#usize
    let i13 ← ring.ntt.least i12 self.prime
    let i14 ← Array.index_usize z 1#usize
    let i15 ← ring.ntt.least i14 self.prime
    let i16 ← Array.index_usize z 2#usize
    let i17 ← ring.ntt.least i16 self.prime
    let i18 ← Array.index_usize z 3#usize
    let i19 ← ring.ntt.least i18 self.prime
    let s ← lift (Array.to_slice (Array.make 4#usize [ i13, i15, i17, i19 ]))
    let x1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 x s
    let a4 := index_mut_back x1
    ok (cont (iter1, a4))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 3:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop2
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (i1 : Std.U64) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (a2 : Slice Std.U64) (blocks : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a3) => ring.ntt.Ntt.forward_loop2.body self i i1 a a1 blocks
      iter1 a3)
    (iter, a2)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 4:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop3.body
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← ring.ntt.least i1 self.prime
    let s ← Slice.update a i i2
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 4:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop3
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => ring.ntt.Ntt.forward_loop3.body self iter1 a1)
    (iter, a)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 6:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop4_loop0.body
  (self : ring.ntt.Ntt) (p : Std.U64) (i : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (blocks : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a2 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a2)
  | some b =>
    let k ← blocks + b
    let i1 ← size * b
    let i2 ← b + 1#usize
    let i3 ← size * i2
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) a2
        { start := i1, «end» := i3 }
    let i4 ← 2#usize * k
    let i5 ← 2#usize * k
    let i6 ← i5 + 1#usize
    let a3 ←
      ring.ntt.Ntt.three
        { prime := p, inverse := i, roots := a, quotients := a1 } k i4 i6
    let s1 ← ring.ntt.split_block s a3 self.prime
    let a4 := index_mut_back s1
    ok (cont (iter1, a4))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 6:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop4_loop0
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize) (p : Std.U64)
  (i : Std.U64) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (a2 : Slice Std.U64) (blocks : Std.Usize)
  (size : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a3) => ring.ntt.Ntt.forward_loop4_loop0.body self p i a a1
      blocks size iter1 a3)
    (iter, a2)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 5:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop4.body
  (self : ring.ntt.Ntt) (p : Std.U64) (i : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (d : Std.Usize) (len : Std.Usize) (a2 : Slice Std.U64) (blocks : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) ((Slice Std.U64) ×
    Std.Usize))
  := do
  if blocks < d
  then
    let i1 ← 4#usize * blocks
    if i1 < len
    then
      let size ← len / blocks
      let a3 ←
        ring.ntt.Ntt.forward_loop4_loop0 self
          { start := 0#usize, «end» := blocks } p i a a1 a2 blocks size
      let blocks1 ← blocks * 4#usize
      ok (cont (a3, blocks1))
    else ok (done (a2, blocks))
  else ok (done (a2, blocks))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 5:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop4
  (self : ring.ntt.Ntt) (p : Std.U64) (i : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (a2 : Slice Std.U64) (d : Std.Usize) (len : Std.Usize) (blocks : Std.Usize) :
  Result ((Slice Std.U64) × Std.Usize)
  := do
  loop
    (fun (a3, blocks1) => ring.ntt.Ntt.forward_loop4.body self p i a a1 d len
      a3 blocks1)
    (a2, blocks)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 7:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop5.body
  (self : ring.ntt.Ntt) (i : Std.U64) (i1 : Std.U64)
  (a : Array Std.U64 16384#usize) (a1 : Array Std.U64 16384#usize)
  (blocks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a2 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a2)
  | some b =>
    let k ← blocks + b
    let i2 ← 4#usize * b
    let i3 ← 4#usize * b
    let i4 ← i3 + 4#usize
    let (x, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) a2
        { start := i2, «end» := i4 }
    let i5 ← Slice.index_usize x 0#usize
    let i6 ← Slice.index_usize x 1#usize
    let i7 ← Slice.index_usize x 2#usize
    let i8 ← Slice.index_usize x 3#usize
    let i9 ← 2#usize * k
    let i10 ← 2#usize * k
    let i11 ← i10 + 1#usize
    let a3 ←
      ring.ntt.Ntt.three
        { prime := i, inverse := i1, roots := a, quotients := a1 } k i9 i11
    let z ←
      ring.ntt.split (Array.make 4#usize [ i5, i6, i7, i8 ]) a3 self.prime
    let i12 ← Array.index_usize z 0#usize
    let i13 ← ring.ntt.least i12 self.prime
    let i14 ← Array.index_usize z 1#usize
    let i15 ← ring.ntt.least i14 self.prime
    let i16 ← Array.index_usize z 2#usize
    let i17 ← ring.ntt.least i16 self.prime
    let i18 ← Array.index_usize z 3#usize
    let i19 ← ring.ntt.least i18 self.prime
    let s ← lift (Array.to_slice (Array.make 4#usize [ i13, i15, i17, i19 ]))
    let x1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 x s
    let a4 := index_mut_back x1
    ok (cont (iter1, a4))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 7:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop5
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (i1 : Std.U64) (a : Array Std.U64 16384#usize)
  (a1 : Array Std.U64 16384#usize) (a2 : Slice Std.U64) (blocks : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a3) => ring.ntt.Ntt.forward_loop5.body self i i1 a a1 blocks
      iter1 a3)
    (iter, a2)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop body 8:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop6.body
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← ring.ntt.least i1 self.prime
    let s ← Slice.update a i i2
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]: loop 8:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.ntt.Ntt.forward_loop6
  (self : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => ring.ntt.Ntt.forward_loop6.body self iter1 a1)
    (iter, a)

/-- [moulin_mpc::ring::ntt::{moulin_mpc::ring::ntt::Ntt}::forward]:
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
def _root_.moulin_mpc.ring.ntt.Ntt.forward
  (self : ring.ntt.Ntt) (a : Slice Std.U64) (d : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let len := Slice.len a
  let b ← core.num.Usize.is_power_of_two d
  massert b
  massert (d >= 4#usize)
  massert (d <= ring.N)
  let i ← len % d
  massert (i = 0#usize)
  let i1 ← core.num.Usize.ilog2 d
  let i2 ← i1 % 2#u32
  if i2 = 1#u32
  then
    let i3 ← len / 2#usize
    let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut a i3
    let i4 := Slice.len low
    let (low1, high1) ←
      ring.ntt.Ntt.forward_loop0 self { start := 0#usize, «end» := i4 }
        self.roots self.quotients low high
    let a1 := split_at_mut_back (low1, high1)
    let (a2, blocks) ←
      ring.ntt.Ntt.forward_loop1 self self.prime self.inverse self.roots
        self.quotients a1 d len 2#usize
    if blocks < d
    then
      ring.ntt.Ntt.forward_loop2 self { start := 0#usize, «end» := blocks }
        self.prime self.inverse self.roots self.quotients a2 blocks
    else ring.ntt.Ntt.forward_loop3 self { start := 0#usize, «end» := len } a2
  else
    let (a1, blocks) ←
      ring.ntt.Ntt.forward_loop4 self self.prime self.inverse self.roots
        self.quotients a d len 1#usize
    if blocks < d
    then
      ring.ntt.Ntt.forward_loop5 self { start := 0#usize, «end» := blocks }
        self.prime self.inverse self.roots self.quotients a1 blocks
    else ring.ntt.Ntt.forward_loop6 self { start := 0#usize, «end» := len } a1

end moulin_mpc
