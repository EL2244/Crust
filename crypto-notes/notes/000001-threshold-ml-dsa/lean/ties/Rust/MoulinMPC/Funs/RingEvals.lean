-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingNtt
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::ring::evals::AUX]
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.evals.AUX : Result (Array ring.ntt.Ntt 3#usize) := do
  let n ← ring.ntt.Ntt.new 2305843009211662337#u64 2046744674361858571#u64
  let n1 ← ring.ntt.Ntt.new 2305843009211596801#u64 144043840689699904#u64
  let n2 ← ring.ntt.Ntt.new 2305843009211400193#u64 1099332825839878591#u64
  ok (Array.make 3#usize [ n, n1, n2 ])

/-- [moulin_mpc::ring::evals::reciprocals]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.reciprocals_loop.body
  (iter : core.ops.range.Range Std.Usize) (reciprocals : Array Std.U64 3#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reciprocals)
  | some c =>
    let i ← 1#u128 <<< 124#i32
    let a ← ring.evals.AUX
    let n ← Array.index_usize a c
    let i1 ← lift (UScalar.cast .U128 n.prime)
    let i2 ← i / i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let a1 ← Array.update reciprocals c i3
    ok (cont (iter1, a1))

/-- [moulin_mpc::ring::evals::reciprocals]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.reciprocals_loop
  (iter : core.ops.range.Range Std.Usize) (reciprocals : Array Std.U64 3#usize)
  :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, reciprocals1) => ring.evals.reciprocals_loop.body iter1
      reciprocals1)
    (iter, reciprocals)

/-- [moulin_mpc::ring::evals::reciprocals]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.reciprocals : Result (Array Std.U64 3#usize) := do
  let reciprocals := Array.repeat 3#usize 0#u64
  ring.evals.reciprocals_loop { start := 0#usize, «end» := 3#usize }
    reciprocals

/-- [moulin_mpc::ring::evals::weighed]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.weighed_loop.body
  (digits : Array Std.U64 4#usize) (factors : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← Array.index_usize digits c
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← Array.index_usize factors c
    let i3 ← ring.prime.product i1 i2
    let sum1 ← lift (core.num.I128.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [moulin_mpc::ring::evals::weighed]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Array Std.U64 4#usize)
  (factors : Array Std.U64 4#usize) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => ring.evals.weighed_loop.body digits factors iter1
      sum1)
    (iter, sum)

/-- [moulin_mpc::ring::evals::weighed]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.evals.weighed
  (digits : Array Std.U64 4#usize) (factors : Array Std.U64 4#usize) :
  Result Std.I128
  := do
  ring.evals.weighed_loop { start := 0#usize, «end» := 4#usize } digits factors
    0#i128

/-- [moulin_mpc::ring::evals::wide]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.wide (a : Std.U64) (b : Std.U64) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  ok (core.num.U128.wrapping_mul i i1)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::digits]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.digits_loop.body
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i1 : Std.Usize) (reciprocals : Array Std.U64 3#usize)
  (iter : core.ops.range.Range Std.Usize) (digits : Array Std.U64 4#usize)
  (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × Std.U128) ((Array Std.U64 4#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digits, sum))
  | some c =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← i * c
    let i3 ← i2 + i1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
    let digits1 ← Array.update digits c i4
    let i5 ← Array.index_usize digits1 c
    let i6 ← Array.index_usize reciprocals c
    let i7 ← ring.evals.wide i5 i6
    let sum1 ← lift (core.num.U128.wrapping_add sum i7)
    ok (cont (iter1, digits1, sum1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::digits]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.digits_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i1 : Std.Usize)
  (reciprocals : Array Std.U64 3#usize) (digits : Array Std.U64 4#usize)
  (sum : Std.U128) :
  Result ((Array Std.U64 4#usize) × Std.U128)
  := do
  loop
    (fun (iter1, digits1, sum1) => ring.evals.Sums.digits_loop.body i s i1
      reciprocals iter1 digits1 sum1)
    (iter, digits, sum)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::digits]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.digits
  (self : ring.evals.Sums) (i : Std.Usize)
  (reciprocals : Array Std.U64 3#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let digits := Array.repeat 4#usize 0#u64
  let sum ← 1#u128 <<< 123#i32
  let (digits1, sum1) ←
    ring.evals.Sums.digits_loop { start := 0#usize, «end» := self.primes }
      self.len self.values i reciprocals digits sum
  let i1 ← sum1 >>> 124#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  Array.update digits1 3#usize i2

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::cofactor]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.cofactor_loop.body
  (skip : Std.Usize) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (product : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some c =>
    if c != skip
    then
      let i ← lift (UScalar.cast .U128 product)
      let a ← ring.evals.AUX
      let n ← Array.index_usize a c
      let i1 ← lift (UScalar.cast .U128 n.prime)
      let i2 ← i * i1
      let i3 ← lift (UScalar.cast .U128 m)
      let i4 ← i2 % i3
      let product1 ← lift (UScalar.cast .U64 i4)
      ok (cont (iter1, product1))
    else ok (cont (iter1, product))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::cofactor]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.cofactor_loop
  (iter : core.ops.range.Range Std.Usize) (skip : Std.Usize) (m : Std.U64)
  (product : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, product1) => ring.evals.Sums.cofactor_loop.body skip m iter1
      product1)
    (iter, product)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::cofactor]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.evals.Sums.cofactor
  (self : ring.evals.Sums) (skip : Std.Usize) (m : Std.U64) :
  Result Std.U64
  := do
  ring.evals.Sums.cofactor_loop { start := 0#usize, «end» := self.primes } skip
    m 1#u64

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::back]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.back_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (c : Std.Usize) (scale : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some e =>
    let i2 ← i1 * c
    let i3 ← i * e
    let start ← i2 + i3
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let i4 ← start + i
    let (element, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start, «end» := i4 }
    let a ← ring.evals.AUX
    let n ← Array.index_usize a c
    let element1 ← ring.ntt.Ntt.backward n element
    let a1 ← ring.evals.AUX
    let n1 ← Array.index_usize a1 c
    let element2 ← ring.ntt.Ntt.scale n1 element1 scale
    let v1 := index_mut_back element2
    let s1 := deref_mut_back v1
    ok (cont (iter1, s1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::back]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.back_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (c : Std.Usize)
  (scale : Std.U64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1) => ring.evals.Sums.back_loop0_loop0.body i i1 c scale
      iter1 s1)
    (iter, s)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::back]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.back_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some c =>
    let a ← ring.evals.AUX
    let n ← Array.index_usize a c
    let i3 ←
      ring.evals.Sums.cofactor
        { degree := i, len := i1, primes := i2, values := s } c n.prime
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← lift (UScalar.cast .U128 i)
    let i6 ← i4 * i5
    let i7 ← lift (UScalar.cast .U128 n.prime)
    let whole ← i6 % i7
    let i8 ← lift (UScalar.cast .U64 whole)
    let i9 ← n.prime - 2#u64
    let i10 ← ring.prime.power i8 i9 n.prime
    let i11 ← lift (UScalar.cast .U128 i10)
    let i12 ← ring.prime.power 2#u64 64#u64 n.prime
    let i13 ← lift (UScalar.cast .U128 i12)
    let i14 ← i11 * i13
    let i15 ← lift (UScalar.cast .U128 n.prime)
    let i16 ← i14 % i15
    let scale ← lift (UScalar.cast .U64 i16)
    let i17 ← i1 / i
    let s1 ←
      ring.evals.Sums.back_loop0_loop0 { start := 0#usize, «end» := i17 } i i1
        s c scale
    ok (cont (iter1, s1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::back]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.back_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1) => ring.evals.Sums.back_loop0.body i i1 i2 iter1 s1)
    (iter, s)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::back]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.back
  (self : ring.evals.Sums) : Result ring.evals.Sums := do
  let s ←
    ring.evals.Sums.back_loop0 { start := 0#usize, «end» := self.primes }
      self.degree self.len self.primes self.values
  ok { self with values := s }

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::residues]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.residues_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (prime : ring.prime.Prime) (iter : core.ops.range.Range Std.Usize)
  (factors : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (ring.prime.Prime × (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (prime, factors))
  | some c =>
    let i3 ←
      ring.evals.Sums.cofactor
        { degree := i, len := i1, primes := i2, values := s } c prime.value
    let i4 ← ring.prime.Prime.grow prime i3
    let a ← Array.update factors c i4
    ok (cont (iter1, a))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::residues]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.residues_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (prime : ring.prime.Prime) (factors : Array Std.U64 4#usize) :
  Result (ring.prime.Prime × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, factors1) => ring.evals.Sums.residues_loop0.body i i1 i2 s
      prime iter1 factors1)
    (iter, factors)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::residues]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.residues_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i3 : Std.U64)
  (i4 : Std.U32) (i5 : Std.U64) (a : Array Std.U64 4#usize) (i6 : Std.U64)
  (factors : Array Std.U64 4#usize) (reciprocals : Array Std.U64 3#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i7 =>
    let a1 ←
      ring.evals.Sums.digits
        { degree := i, len := i1, primes := i2, values := s } i7 reciprocals
    let i8 ← ring.evals.weighed a1 factors
    let i9 ←
      ring.prime.Prime.shrink
        { value := i3, bits := i4, inverse := i5, digits := a, square := i6 }
        i8
    let s1 ← Slice.update out i7 i9
    ok (cont (iter1, s1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::residues]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.residues_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i3 : Std.U64) (i4 : Std.U32) (i5 : Std.U64) (a : Array Std.U64 4#usize)
  (i6 : Std.U64) (out : Slice Std.U64) (factors : Array Std.U64 4#usize)
  (reciprocals : Array Std.U64 3#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => ring.evals.Sums.residues_loop1.body i i1 i2 s i3 i4
      i5 a i6 factors reciprocals iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::residues]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.residues
  (self : ring.evals.Sums) (prime : ring.prime.Prime) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  massert (i = self.len)
  let self1 ← ring.evals.Sums.back self
  let factors := Array.repeat 4#usize 0#u64
  let reciprocals ← ring.evals.reciprocals
  let (prime1, factors1) ←
    ring.evals.Sums.residues_loop0 { start := 0#usize, «end» := self1.primes }
      self1.degree self1.len self1.primes self1.values prime factors
  let i1 ← ring.evals.Sums.cofactor self1 3#usize prime1.value
  let i2 ← ring.prime.Prime.sub prime1 0#u64 i1
  let i3 ← ring.prime.Prime.grow prime1 i2
  let a ← Array.update factors1 3#usize i3
  ring.evals.Sums.residues_loop1 { start := 0#usize, «end» := self1.len }
    self1.degree self1.len self1.primes self1.values prime1.value prime1.bits
    prime1.inverse prime1.digits prime1.square out a reciprocals

/-- [moulin_mpc::ring::evals::LAZY]
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.ring.evals.LAZY : Std.Usize := 16#usize

/-- [moulin_mpc::ring::evals::add_row]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.add_row_loop0_loop0.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) («open» : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some i =>
    let i1 ← Slice.index_usize «open» i
    let i2 ← Slice.index_usize x i
    let i3 ← Slice.index_usize y i
    let i4 ← ring.evals.wide i2 i3
    let i5 ← lift (core.num.U128.wrapping_add i1 i4)
    let s ← Slice.update «open» i i5
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::evals::add_row]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.add_row_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («open» : Slice Std.U128)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, open1) => ring.evals.add_row_loop0_loop0.body x y iter1 open1)
    (iter, «open»)

/-- [moulin_mpc::ring::evals::add_row]: loop body 2:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.add_row_loop0_loop1.body
  (aux : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) («open» : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U128)) ((Slice Std.U64) × (Slice Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «open»))
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize «open» i
    let i3 ← ring.ntt.Ntt.reduce aux i2
    let i4 ← ring.ntt.Ntt.add aux i1 i3
    let s ← Slice.update out i i4
    let s1 ← Slice.update «open» i 0#u128
    ok (cont (iter1, s, s1))

/-- [moulin_mpc::ring::evals::add_row]: loop 2:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.add_row_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (aux : ring.ntt.Ntt)
  (out : Slice Std.U64) («open» : Slice Std.U128) :
  Result ((Slice Std.U64) × (Slice Std.U128))
  := do
  loop
    (fun (iter1, out1, open1) => ring.evals.add_row_loop0_loop1.body aux iter1
      out1 open1)
    (iter, out, «open»)

/-- [moulin_mpc::ring::evals::add_row]: loop body 3:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.add_row_loop0_loop2.body
  (aux : ring.ntt.Ntt) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) («open» : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U128)) ((Slice Std.U64) × (Slice Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «open»))
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize «open» i
    let i3 ← ring.ntt.Ntt.reduce aux i2
    let i4 ← ring.ntt.Ntt.add aux i1 i3
    let s ← Slice.update out i i4
    let s1 ← Slice.update «open» i 0#u128
    ok (cont (iter1, s, s1))

/-- [moulin_mpc::ring::evals::add_row]: loop 3:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.add_row_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (aux : ring.ntt.Ntt)
  (out : Slice Std.U64) («open» : Slice Std.U128) :
  Result ((Slice Std.U64) × (Slice Std.U128))
  := do
  loop
    (fun (iter1, out1, open1) => ring.evals.add_row_loop0_loop2.body aux iter1
      out1 open1)
    (iter, out, «open»)

/-- [moulin_mpc::ring::evals::add_row]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.add_row_loop0.body
  (aux : ring.ntt.Ntt) (row : Slice Std.U64) (vector : Slice Std.U64)
  (degree : Std.Usize) (columns : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  («open» : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U128)) ((Slice Std.U64) × (Slice Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «open»))
  | some j =>
    let i ← degree * j
    let i1 ← j + 1#usize
    let i2 ← degree * i1
    let x ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) row { start := i, «end» := i2 }
    let i3 ← degree * j
    let i4 ← j + 1#usize
    let i5 ← degree * i4
    let y ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) vector { start := i3, «end» := i5 }
    let open1 ←
      ring.evals.add_row_loop0_loop0 { start := 0#usize, «end» := degree }
        «open» x y
    let i6 ← j + 1#usize
    let i7 ← i6 % ring.evals.LAZY
    if i7 = 0#usize
    then
      let (out1, open2) ←
        ring.evals.add_row_loop0_loop1 { start := 0#usize, «end» := degree }
          aux out open1
      ok (cont (iter1, out1, open2))
    else
      let i8 ← j + 1#usize
      if i8 = columns
      then
        let (out1, open2) ←
          ring.evals.add_row_loop0_loop2 { start := 0#usize, «end» := degree }
            aux out open1
        ok (cont (iter1, out1, open2))
      else ok (cont (iter1, out, open1))

/-- [moulin_mpc::ring::evals::add_row]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.add_row_loop0
  (iter : core.ops.range.Range Std.Usize) (aux : ring.ntt.Ntt)
  (out : Slice Std.U64) («open» : Slice Std.U128) (row : Slice Std.U64)
  (vector : Slice Std.U64) (degree : Std.Usize) (columns : Std.Usize) :
  Result ((Slice Std.U64) × (Slice Std.U128))
  := do
  loop
    (fun (iter1, out1, open1) => ring.evals.add_row_loop0.body aux row vector
      degree columns iter1 out1 open1)
    (iter, out, «open»)

/-- [moulin_mpc::ring::evals::add_row]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.add_row
  (aux : ring.ntt.Ntt) (out : Slice Std.U64) («open» : Slice Std.U128)
  (row : Slice Std.U64) (vector : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U128))
  := do
  let degree := Slice.len out
  let i := Slice.len vector
  let i1 := Slice.len out
  let columns ← i / i1
  ring.evals.add_row_loop0 { start := 0#usize, «end» := columns } aux out
    «open» row vector degree columns

/-- [moulin_mpc::ring::evals::add_one]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.add_one_loop.body
  (aux : ring.ntt.Ntt) (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← Slice.index_usize y i
    let i4 ← ring.evals.wide i2 i3
    let i5 ← ring.ntt.Ntt.reduce aux i4
    let i6 ← ring.ntt.Ntt.add aux i1 i5
    let s ← Slice.update out i i6
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::evals::add_one]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.add_one_loop
  (iter : core.ops.range.Range Std.Usize) (aux : ring.ntt.Ntt)
  (out : Slice Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => ring.evals.add_one_loop.body aux x y iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::evals::add_one]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.add_one
  (aux : ring.ntt.Ntt) (out : Slice Std.U64) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) x { «end» := i }
  let i1 := Slice.len out
  let y1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) y { «end» := i1 }
  let i2 := Slice.len out
  ring.evals.add_one_loop { start := 0#usize, «end» := i2 } aux out x1 y1

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::row]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Evals.row
  (self : ring.evals.Evals) (c : Std.Usize) : Result (Slice Std.U64) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.values
  let i ← self.len * c
  let i1 ← c + 1#usize
  let i2 ← self.len * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) v
    { start := i, «end» := i2 }

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_product]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.add_product_loop0_loop0.body
  (vector : ring.evals.Evals) (degree : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i4 : Std.Usize)
  (width : Std.Usize) (i5 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  («open» : moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)))
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s2, «open»))
  | some r =>
    let s3 ←
      ring.evals.Evals.row
        { degree := i1, len := i2, primes := i3, values := s } c
    let i6 ← vector.len * r
    let i7 ← r + 1#usize
    let i8 ← vector.len * i7
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s3 { start := i6, «end» := i8 }
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s2
    let i9 ← i * c
    let i10 ← degree * r
    let i11 ← i9 + i10
    let i12 ← i * c
    let i13 ← r + 1#usize
    let i14 ← degree * i13
    let i15 ← i12 + i14
    let (out, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i11, «end» := i15 }
    if vector.len > degree
    then
      let a ← ring.evals.AUX
      let n ← Array.index_usize a c
      let (v1, deref_mut_back1) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U128.Insts.ZeroizeDefaultIsZeroes) «open»
      let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v1)
      let s5 ←
        ring.evals.Evals.row
          { degree := i4, len := width, primes := i5, values := s1 } c
      let (out1, s6) ← ring.evals.add_row n out s4 row s5
      let v2 := deref_mut_back2 s6
      let open1 := deref_mut_back1 v2
      let v3 := index_mut_back out1
      let s7 := deref_mut_back v3
      ok (cont (iter1, s7, open1))
    else
      let a ← ring.evals.AUX
      let n ← Array.index_usize a c
      let s4 ←
        ring.evals.Evals.row
          { degree := i4, len := width, primes := i5, values := s1 } c
      let out1 ← ring.evals.add_one n out row s4
      let v1 := index_mut_back out1
      let s5 := deref_mut_back v1
      ok (cont (iter1, s5, «open»))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_product]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.add_product_loop0_loop0
  (vector : ring.evals.Evals) (iter : core.ops.range.Range Std.Usize)
  (degree : Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i4 : Std.Usize)
  (width : Std.Usize) (i5 : Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  («open» : moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) (c : Std.Usize)
  :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)))
  := do
  loop
    (fun (iter1, s3, open1) => ring.evals.Sums.add_product_loop0_loop0.body
      vector degree i i1 i2 i3 s1 i4 width i5 s2 c iter1 s3 open1)
    (iter, s, «open»)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_product]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.add_product_loop0.body
  (vector : ring.evals.Evals) (degree : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i4 : Std.Usize)
  (width : Std.Usize) (i5 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  («open» : moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s2)
  | some c =>
    let i6 ← i / degree
    let (s3, open1) ←
      ring.evals.Sums.add_product_loop0_loop0 vector
        { start := 0#usize, «end» := i6 } degree i s2 i1 i2 i3 s i4 width i5 s1
        «open» c
    ok (cont (iter1, s3, open1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_product]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.add_product_loop0
  (vector : ring.evals.Evals) (iter : core.ops.range.Range Std.Usize)
  (degree : Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i4 : Std.Usize)
  (width : Std.Usize) (i5 : Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  («open» : moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s3, open1) => ring.evals.Sums.add_product_loop0.body vector
      degree i i1 i2 i3 s1 i4 width i5 s2 iter1 s3 open1)
    (iter, s, «open»)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_product]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.add_product
  (self : ring.evals.Sums) (matrix : ring.evals.Evals)
  (vector : ring.evals.Evals) :
  Result ring.evals.Sums
  := do
  let i ← self.len / self.degree
  let i1 ← i * vector.len
  massert (matrix.len = i1)
  massert (matrix.primes >= self.primes)
  massert (vector.primes >= self.primes)
  let degree ← if vector.len > self.degree
               then ok self.degree
               else ok 0#usize
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 degree
  let «open» ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U128.Insts.ZeroizeDefaultIsZeroes) v
  let s ←
    ring.evals.Sums.add_product_loop0 vector
      { start := 0#usize, «end» := self.primes } self.degree self.len
      self.values matrix.degree matrix.len matrix.primes matrix.values
      vector.degree vector.len vector.primes vector.values «open»
  ok { self with values := s }

/-- [moulin_mpc::ring::evals::primes_for]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.primes_for (bits : Std.U32) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize bits)
  let i1 ← i + 62#usize
  let count ← i1 / 61#usize
  massert (count <= 3#usize)
  ok count

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::zero]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.zero
  (degree : Std.Usize) (bits : Std.U32) (len : Std.Usize) :
  Result ring.evals.Sums
  := do
  let primes ← ring.evals.primes_for bits
  let i ← primes * len
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  ok { degree, len, primes, values := s }

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::in_rows]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Evals.in_rows_loop0_loop0.body
  (aux : ring.ntt.Ntt) («from» : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (ring.ntt.Ntt × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (aux, «to»))
  | some i =>
    let i1 ← Slice.index_usize «from» i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let i3 ← 2#u64 * aux.prime
    let i4 ← lift (core.num.U64.wrapping_add i2 i3)
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::in_rows]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Evals.in_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (aux : ring.ntt.Ntt)
  («from» : Slice Std.I64) («to» : Slice Std.U64) :
  Result (ring.ntt.Ntt × (Slice Std.U64))
  := do
  loop
    (fun (iter1, to1) => ring.evals.Evals.in_rows_loop0_loop0.body aux «from»
      iter1 to1)
    (iter, «to»)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::in_rows]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Evals.in_rows_loop0.body
  (degree : Std.Usize) (rows : Std.Usize) (coefficients : Slice Std.I64)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some e =>
    let a ← ring.evals.AUX
    let i ← len / degree
    let i1 ← e / i
    let aux ← Array.index_usize a i1
    let i2 ← len / degree
    let i3 ← e % i2
    let start ← degree * i3
    let i4 ← start + degree
    let «from» ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) coefficients { start, «end» := i4 }
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) values
    let i5 ← degree * e
    let i6 ← e + 1#usize
    let i7 ← degree * i6
    let («to», index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i5, «end» := i7 }
    let (aux1, to1) ←
      ring.evals.Evals.in_rows_loop0_loop0
        { start := 0#usize, «end» := degree } aux «from» «to»
    let to2 ← ring.ntt.Ntt.forward aux1 to1 rows
    let v1 := index_mut_back to2
    let values1 := deref_mut_back v1
    ok (cont (iter1, values1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::in_rows]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Evals.in_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (rows : Std.Usize) (coefficients : Slice Std.I64) (len : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, values1) => ring.evals.Evals.in_rows_loop0.body degree rows
      coefficients len iter1 values1)
    (iter, values)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::in_rows]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Evals.in_rows
  (degree : Std.Usize) (rows : Std.Usize) (bits : Std.U32)
  (coefficients : Slice Std.I64) :
  Result ring.evals.Evals
  := do
  let len := Slice.len coefficients
  let primes ← ring.evals.primes_for bits
  let i ← primes * len
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← len / degree
  let i2 ← primes * i1
  let values1 ←
    ring.evals.Evals.in_rows_loop0 { start := 0#usize, «end» := i2 } degree
      rows coefficients len values
  ok { degree, len, primes, values := values1 }

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::of]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Evals.of
  (degree : Std.Usize) (bits : Std.U32) (coefficients : Slice Std.I64) :
  Result ring.evals.Evals
  := do
  ring.evals.Evals.in_rows degree degree bits coefficients

/-- [moulin_mpc::ring::evals::dot]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.dot_loop0_loop0.body
  (a : Slice Std.U64) (b : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) («open» : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← ring.evals.wide i1 i2
    let open1 ← lift (core.num.U128.wrapping_add «open» i3)
    ok (cont (iter1, open1))

/-- [moulin_mpc::ring::evals::dot]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.dot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) («open» : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, open1) => ring.evals.dot_loop0_loop0.body a b iter1 open1)
    (iter, «open»)

/-- [moulin_mpc::ring::evals::dot]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.dot_loop0.body
  (aux : ring.ntt.Ntt) (x : Slice Std.U64) (y : Slice Std.U64) (sum : Std.U64)
  (start : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  let i := Slice.len x
  if start < i
  then
    let i1 := Slice.len x
    let i2 ← i1 - start
    let «end» ←
      if i2 > ring.evals.LAZY
      then start + ring.evals.LAZY
      else ok (Slice.len x)
    let a ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start, «end» }
    let b ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) y { start, «end» }
    let i3 := Slice.len a
    let «open» ←
      ring.evals.dot_loop0_loop0 { start := 0#usize, «end» := i3 } a b 0#u128
    let i4 ← ring.ntt.Ntt.reduce aux «open»
    let sum1 ← ring.ntt.Ntt.add aux sum i4
    ok (cont (sum1, «end»))
  else ok (done sum)

/-- [moulin_mpc::ring::evals::dot]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.dot_loop0
  (aux : ring.ntt.Ntt) (x : Slice Std.U64) (y : Slice Std.U64) (sum : Std.U64)
  (start : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (sum1, start1) => ring.evals.dot_loop0.body aux x y sum1 start1)
    (sum, start)

/-- [moulin_mpc::ring::evals::dot]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.evals.dot
  (aux : ring.ntt.Ntt) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result Std.U64
  := do
  ring.evals.dot_loop0 aux x y 0#u64 0#usize

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_inner]: loop body 2:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.add_inner_loop0_loop0_loop0.body
  (i : Std.Usize) (width : Std.Usize) (c : Std.Usize) (r : Std.Usize)
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some run =>
    let a ← ring.evals.AUX
    let n ← Array.index_usize a c
    let i1 ← width * run
    let i2 ← run + 1#usize
    let i3 ← width * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i1, «end» := i3 }
    let i4 ← width * run
    let i5 ← run + 1#usize
    let i6 ← width * i5
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) y { start := i4, «end» := i6 }
    let sum ← ring.evals.dot n s1 s2
    let i7 ← i * c
    let i8 ← ring.BASE * r
    let i9 ← i7 + i8
    let i10 ← run % ring.BASE
    let «at» ← i9 + i10
    let a1 ← ring.evals.AUX
    let n1 ← Array.index_usize a1 c
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        «at»
    let i12 ← ring.ntt.Ntt.add n1 i11 sum
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 «at»
    let v2 := index_mut_back i12
    let s3 := deref_mut_back v2
    ok (cont (iter1, s3))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_inner]: loop 2:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.add_inner_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (width : Std.Usize)
  (c : Std.Usize) (r : Std.Usize) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1) => ring.evals.Sums.add_inner_loop0_loop0_loop0.body i
      width c r x y iter1 s1)
    (iter, s)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_inner]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.add_inner_loop0_loop0.body
  (vector : ring.evals.Evals) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i4 : Std.Usize) (len : Std.Usize) (i5 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (width : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s2)
  | some r =>
    let s3 ←
      ring.evals.Evals.row
        { degree := i1, len := i2, primes := i3, values := s } c
    let i6 ← vector.len * r
    let i7 ← r + 1#usize
    let i8 ← vector.len * i7
    let x ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s3 { start := i6, «end» := i8 }
    let y ←
      ring.evals.Evals.row { degree := i4, len, primes := i5, values := s1 } c
    let i9 ← vector.len / width
    let s4 ←
      ring.evals.Sums.add_inner_loop0_loop0_loop0
        { start := 0#usize, «end» := i9 } i s2 width c r x y
    ok (cont (iter1, s4))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_inner]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.add_inner_loop0_loop0
  (vector : ring.evals.Evals) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i4 : Std.Usize)
  (len : Std.Usize) (i5 : Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (width : Std.Usize)
  (c : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s3) => ring.evals.Sums.add_inner_loop0_loop0.body vector i i1
      i2 i3 s1 i4 len i5 s2 width c iter1 s3)
    (iter, s)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_inner]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.add_inner_loop0.body
  (vector : ring.evals.Evals) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i4 : Std.Usize) (len : Std.Usize) (i5 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s2)
  | some c =>
    let i6 ← i / ring.BASE
    let s3 ←
      ring.evals.Sums.add_inner_loop0_loop0 vector
        { start := 0#usize, «end» := i6 } i s2 i1 i2 i3 s i4 len i5 s1 width c
    ok (cont (iter1, s3))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_inner]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.add_inner_loop0
  (vector : ring.evals.Evals) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i4 : Std.Usize)
  (len : Std.Usize) (i5 : Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (width : Std.Usize)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s3) => ring.evals.Sums.add_inner_loop0.body vector i i1 i2 i3
      s1 i4 len i5 s2 width iter1 s3)
    (iter, s)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::add_inner]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.add_inner
  (self : ring.evals.Sums) (matrix : ring.evals.Evals)
  (vector : ring.evals.Evals) :
  Result ring.evals.Sums
  := do
  let width ← vector.degree / ring.BASE
  massert (self.degree = ring.BASE)
  let i ← self.len / ring.BASE
  let i1 ← i * vector.len
  massert (matrix.len = i1)
  massert (matrix.degree = vector.degree)
  massert (matrix.primes >= self.primes)
  massert (vector.primes >= self.primes)
  let s ←
    ring.evals.Sums.add_inner_loop0 vector
      { start := 0#usize, «end» := self.primes } self.len self.values
      matrix.degree matrix.len matrix.primes matrix.values vector.degree
      vector.len vector.primes vector.values width
  ok { self with values := s }

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::of_parts]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Evals.of_parts
  (degree : Std.Usize) (bits : Std.U32) (coefficients : Slice Std.I64) :
  Result ring.evals.Evals
  := do
  ring.evals.Evals.in_rows degree ring.BASE bits coefficients

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::words]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.words_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (reciprocals : Array Std.U64 3#usize) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i3 =>
    let digits ←
      ring.evals.Sums.digits
        { degree := i, len := i1, primes := i2, values := s } i3 reciprocals
    let i4 ← Array.index_usize digits 0#usize
    let i5 ← Array.index_usize digits 3#usize
    let a ← ring.evals.AUX
    let n ← Array.index_usize a 0#usize
    let i6 ← lift (core.num.U64.wrapping_mul i5 n.prime)
    let i7 ← lift (core.num.U64.wrapping_sub i4 i6)
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i3
    let v1 := index_mut_back i7
    let s1 := deref_mut_back v1
    ok (cont (iter1, s1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::words]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.words_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (reciprocals : Array Std.U64 3#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1) => ring.evals.Sums.words_loop.body i i1 i2 reciprocals
      iter1 s1)
    (iter, s)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::words]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.words
  (self : ring.evals.Sums) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  massert (self.primes = 1#usize)
  let self1 ← ring.evals.Sums.back self
  let reciprocals ← ring.evals.reciprocals
  ring.evals.Sums.words_loop { start := 0#usize, «end» := self1.len }
    self1.degree self1.len self1.primes self1.values reciprocals

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::row_mut]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.row_mut
  (self : ring.evals.Sums) (c : Std.Usize) :
  Result ((Slice Std.U64) × (Slice Std.U64 → ring.evals.Sums))
  := do
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.values
  let i ← self.len * c
  let i1 ← c + 1#usize
  let i2 ← self.len * i1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) v { start := i, «end» := i2 }
  let back :=
    fun s1 =>
      let v1 := index_mut_back s1
      let s2 := deref_mut_back v1
      { self with values := s2 }
  ok (s, back)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::integers]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Sums.integers_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (first : Std.U64)
  (second : Std.U64) (reciprocals : Array Std.U64 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i3 =>
    let digits ←
      ring.evals.Sums.digits
        { degree := i, len := i1, primes := i2, values := s } i3 reciprocals
    let i4 ← Array.index_usize digits 0#usize
    let i5 ← ring.evals.wide i4 second
    let i6 ← Array.index_usize digits 1#usize
    let i7 ← ring.evals.wide i6 first
    let sum ← lift (core.num.U128.wrapping_add i5 i7)
    let i8 ← ring.evals.wide first second
    let i9 ← Array.index_usize digits 3#usize
    let i10 ← lift (UScalar.cast .U128 i9)
    let i11 ← lift (core.num.U128.wrapping_mul i8 i10)
    let i12 ← lift (core.num.U128.wrapping_sub sum i11)
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v i3
    let i13 ← lift (UScalar.hcast .I128 i12)
    let v1 := index_mut_back i13
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::integers]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Sums.integers_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (first : Std.U64) (second : Std.U64) (reciprocals : Array Std.U64 3#usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, out1) => ring.evals.Sums.integers_loop.body i i1 i2 s first
      second reciprocals iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Sums}::integers]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Sums.integers
  (self : ring.evals.Sums) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  massert (self.primes = 2#usize)
  let self1 ← ring.evals.Sums.back self
  let a ← ring.evals.AUX
  let n ← Array.index_usize a 0#usize
  let a1 ← ring.evals.AUX
  let n1 ← Array.index_usize a1 1#usize
  let reciprocals ← ring.evals.reciprocals
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 self1.len
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) v
  ring.evals.Sums.integers_loop { start := 0#usize, «end» := self1.len }
    self1.degree self1.len self1.primes self1.values n.prime n1.prime
    reciprocals out

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::times]: loop body 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Evals.times_loop0_loop0.body
  (c : Std.Usize) (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← ring.evals.AUX
    let n ← Array.index_usize a c
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← ring.evals.wide i1 i2
    let i4 ← ring.ntt.Ntt.reduce n i3
    let s ← Slice.update out i i4
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::times]: loop 1:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Evals.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => ring.evals.Evals.times_loop0_loop0.body c x y iter1
      out1)
    (iter, out)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::times]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Evals.times_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let x ←
      ring.evals.Evals.row
        { degree := i, len := i1, primes := i2, values := s } c
    let y ←
      ring.evals.Evals.row
        { degree := i3, len := i4, primes := i5, values := s1 } c
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) values
    let i6 ← i1 * c
    let i7 ← c + 1#usize
    let i8 ← i1 * i7
    let (out, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i6, «end» := i8 }
    let i9 := Slice.len out
    let out1 ←
      ring.evals.Evals.times_loop0_loop0 { start := 0#usize, «end» := i9 } c x
        y out
    let v1 := index_mut_back out1
    let values1 := deref_mut_back v1
    ok (cont (iter1, values1))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::times]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Evals.times_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, values1) => ring.evals.Evals.times_loop0.body i i1 i2 s i3 i4
      i5 s1 iter1 values1)
    (iter, values)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::times]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Evals.times
  (self : ring.evals.Evals) (raised : ring.evals.Evals) :
  Result ring.evals.Evals
  := do
  massert (raised.len = self.len)
  massert (raised.primes >= self.primes)
  let i ← self.primes * self.len
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let values1 ←
    ring.evals.Evals.times_loop0 { start := 0#usize, «end» := self.primes }
      self.degree self.len self.primes self.values raised.degree raised.len
      raised.primes raised.values values
  ok { self with values := values1 }

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::raised]: loop body 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.evals.Evals.raised_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some c =>
    let a ← ring.evals.AUX
    let n ← Array.index_usize a c
    let word ← ring.prime.power 2#u64 64#u64 n.prime
    let a1 ← ring.evals.AUX
    let n1 ← Array.index_usize a1 c
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← i * c
    let i2 ← c + 1#usize
    let i3 ← i * i2
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i1, «end» := i3 }
    let s2 ← ring.ntt.Ntt.scale n1 s1 word
    let v1 := index_mut_back s2
    let s3 := deref_mut_back v1
    ok (cont (iter1, s3))

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::raised]: loop 0:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.evals.Evals.raised_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1) => ring.evals.Evals.raised_loop.body i iter1 s1)
    (iter, s)

/-- [moulin_mpc::ring::evals::{moulin_mpc::ring::evals::Evals}::raised]:
    Source: 'moulin/mpc/src/ring/evals.rs' -/
def _root_.moulin_mpc.ring.evals.Evals.raised
  (self : ring.evals.Evals) : Result ring.evals.Evals := do
  let s ←
    ring.evals.Evals.raised_loop { start := 0#usize, «end» := self.primes }
      self.len self.values
  ok { self with values := s }

end moulin_mpc
