-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.RingInt192
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::first]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.first
  (self : ring.prime.Modulus) : Result Std.Usize := do
  match self with
  | ring.prime.Modulus.Q1 => ok 0#usize
  | ring.prime.Modulus.Q2 => ok 0#usize
  | ring.prime.Modulus.Q3 => ok 1#usize
  | ring.prime.Modulus.Rest => ok 1#usize

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::count]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.count
  (self : ring.prime.Modulus) : Result Std.Usize := do
  match self with
  | ring.prime.Modulus.Q1 => ok 4#usize
  | ring.prime.Modulus.Q2 => ok 3#usize
  | ring.prime.Modulus.Q3 => ok 2#usize
  | ring.prime.Modulus.Rest => ok 3#usize

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::end]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.end (self : ring.prime.Modulus) : Result Std.Usize := do
  let i ← ring.prime.Modulus.first self
  let i1 ← ring.prime.Modulus.count self
  i + i1

/-- [moulin_mpc::ring::prime::TRIES]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.ring.prime.TRIES : Std.Usize := 1024#usize

/-- [moulin_mpc::ring::prime::power]: loop body 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.power_loop.body
  (p : Std.U64) (x : Std.U64) (e : Std.U64) (result : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64 × Std.U64) Std.U64)
  := do
  if e > 0#u64
  then
    let i ← lift (e &&& 1#u64)
    let result1 ←
      if i = 1#u64
      then
        do
        let i1 ← lift (UScalar.cast .U128 result)
        let i2 ← lift (UScalar.cast .U128 x)
        let i3 ← i1 * i2
        let i4 ← lift (UScalar.cast .U128 p)
        let i5 ← i3 % i4
        ok (UScalar.cast .U64 i5)
      else ok result
    let i1 ← lift (UScalar.cast .U128 x)
    let i2 ← lift (UScalar.cast .U128 x)
    let i3 ← i1 * i2
    let i4 ← lift (UScalar.cast .U128 p)
    let i5 ← i3 % i4
    let x1 ← lift (UScalar.cast .U64 i5)
    let e1 ← e >>> 1#i32
    ok (cont (x1, e1, result1))
  else ok (done result)

/-- [moulin_mpc::ring::prime::power]: loop 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.power_loop
  (x : Std.U64) (e : Std.U64) (p : Std.U64) (result : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (x1, e1, result1) => ring.prime.power_loop.body p x1 e1 result1)
    (x, e, result)

/-- [moulin_mpc::ring::prime::power]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.power
  (x : Std.U64) (e : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let x1 ← x % p
  ring.prime.power_loop x1 e p 1#u64

/-- [moulin_mpc::ring::prime::least_power]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.least_power (e : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let x ← ring.prime.power 2#u64 e p
  let i ← p / 2#u64
  if x > i
  then ok (core.num.U64.wrapping_sub x p)
  else ok x

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::new]: loop body 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.Prime.new_loop.body
  (value : Std.U64) (inverse : Std.U64) (i : Std.I32) :
  Result (ControlFlow (Std.U64 × Std.I32) Std.U64)
  := do
  if i < 5#i32
  then
    let i1 ← lift (core.num.U64.wrapping_mul value inverse)
    let i2 ← lift (core.num.U64.wrapping_sub 2#u64 i1)
    let inverse1 ← lift (core.num.U64.wrapping_mul inverse i2)
    let i3 ← i + 1#i32
    ok (cont (inverse1, i3))
  else ok (done inverse)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::new]: loop 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.Prime.new_loop
  (value : Std.U64) (inverse : Std.U64) (i : Std.I32) : Result Std.U64 := do
  loop
    (fun (inverse1, i1) => ring.prime.Prime.new_loop.body value inverse1 i1)
    (inverse, i)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::new]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.new (value : Std.U64) : Result ring.prime.Prime := do
  let i ← value % 4#u64
  massert (i = 1#u64)
  let i1 ← 1#u64 <<< 62#i32
  massert (value < i1)
  let inverse ← ring.prime.Prime.new_loop value value 0#i32
  let i2 ← ring.prime.least_power 64#u64 value
  let i3 ← ring.prime.least_power 112#u64 value
  let i4 ← ring.prime.least_power 160#u64 value
  let i5 ← ring.prime.least_power 208#u64 value
  let i6 ← lift (core.num.U64.leading_zeros value)
  let i7 ← 64#u32 - i6
  let i8 ← ring.prime.least_power 128#u64 value
  ok
    {
      value,
      bits := i7,
      inverse,
      digits := (Array.make 4#usize [ i2, i3, i4, i5 ]),
      square := i8
    }

/-- [moulin_mpc::ring::prime::PRIMES]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.prime.PRIMES : Result (Array ring.prime.Prime 4#usize) := do
  let p ← ring.prime.Prime.new 1125899906842033#u64
  let p1 ← ring.prime.Prime.new 17179869041#u64
  let p2 ← ring.prime.Prime.new 17179868977#u64
  let p3 ← ring.prime.Prime.new 70368744176561#u64
  ok (Array.make 4#usize [ p, p1, p2, p3 ])

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::raise]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.raise
  (self : ring.prime.Prime) (x : Std.I64) : Result Std.U64 := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← lift (IScalar.hcast .U64 x)
  let i2 ← moulin_core.field.if_negative i1 self.value
  ok (core.num.U64.wrapping_add i i2)

/-- [moulin_mpc::ring::prime::product]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.product
  (x : Std.I64) (residue : Std.U64) : Result Std.I128 := do
  let i ← lift (IScalar.cast .I128 x)
  let i1 ← lift (UScalar.hcast .I64 residue)
  let i2 ← lift (IScalar.cast .I128 i1)
  ok (core.num.I128.wrapping_mul i i2)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::shrink]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.shrink
  (self : ring.prime.Prime) (x : Std.I128) : Result Std.U64 := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← lift (core.num.U64.wrapping_mul i self.inverse)
  let i2 ← lift (UScalar.hcast .I64 i1)
  let multiple ← ring.prime.product i2 self.value
  let i3 ← lift (core.num.I128.wrapping_sub x multiple)
  let i4 ← i3 >>> 64#i32
  let i5 ← lift (IScalar.cast .I64 i4)
  ring.prime.Prime.raise self i5

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::of_big]: loop body 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.Prime.of_big_loop.body
  (a : Array Std.U64 4#usize) (x : ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← 48#u32 * i1
    let i3 ← ring.int192.I192.shr x i2
    let i4 ← ring.int192.I192.low_i64 i3
    let i5 ← 1#i64 <<< 48#i32
    let i6 ← i5 - 1#i64
    let i7 ← lift (i4 &&& i6)
    let i8 ← Array.index_usize a i
    let i9 ← ring.prime.product i7 i8
    let sum1 ← lift (core.num.I128.wrapping_add sum i9)
    ok (cont (iter1, sum1))

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::of_big]: loop 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.Prime.of_big_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 4#usize)
  (x : ring.int192.I192) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => ring.prime.Prime.of_big_loop.body a x iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::of_big]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.of_big
  (self : ring.prime.Prime) (x : ring.int192.I192) : Result Std.U64 := do
  let i ← ring.int192.I192.shr x 144#u32
  let i1 ← ring.int192.I192.low_i64 i
  let i2 ← Array.index_usize self.digits 3#usize
  let sum ← ring.prime.product i1 i2
  let sum1 ←
    ring.prime.Prime.of_big_loop { start := 0#usize, «end» := 3#usize }
      self.digits x sum
  ring.prime.Prime.shrink self sum1

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::of_wide]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.of_wide
  (self : ring.prime.Prime) (x : Std.I128) : Result Std.U64 := do
  let i ← 1#i128 <<< 63#i32
  let i1 ← lift (core.num.I128.wrapping_add x i)
  let i2 ← i1 >>> 64#i32
  let high ← lift (IScalar.cast .I64 i2)
  let low ← lift (IScalar.cast .I64 x)
  let i3 ← ring.prime.product high self.square
  let i4 ← Array.index_usize self.digits 0#usize
  let i5 ← ring.prime.product low i4
  let i6 ← lift (core.num.I128.wrapping_add i3 i5)
  ring.prime.Prime.shrink self i6

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::draw]: loop body 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.Prime.draw_loop.body
  (self : ring.prime.Prime) (stream : moulin_core.hash.Stream)
  (bytes : moulin_core.secret.Secret (Array Std.U8 8#usize)) (x : Std.U64)
  (refused : Bool) (room : Std.Usize) :
  Result (ControlFlow (moulin_core.hash.Stream × (moulin_core.secret.Secret
    (Array Std.U8 8#usize)) × Std.U64 × Bool × Std.Usize)
    (moulin_core.hash.Stream × Std.U64 × Bool))
  := do
  if refused
  then
    if room > 0#usize
    then
      let (a, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) bytes
      let i ← lift (UScalar.cast .Usize self.bits)
      let i1 ← i + 7#usize
      let i2 ← i1 / 8#usize
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := i2 }
      let (stream1, s1) ← moulin_core.hash.Stream.fill stream s
      let a1 := index_mut_back s1
      let bytes1 := deref_mut_back a1
      let a2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
      let i3 ← lift (core.num.U64.from_le_bytes a2)
      let i4 ← 64#u32 - self.bits
      let i5 ← core.num.U64.MAX >>> i4
      let x1 ← lift (i3 &&& i5)
      let refused1 ← ct.open core.core.marker.CopyBool (x1 >= self.value)
      let room1 ← room - 1#usize
      ok (cont (stream1, bytes1, x1, refused1, room1))
    else ok (done (stream, x, true))
  else ok (done (stream, x, false))

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::draw]: loop 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.Prime.draw_loop
  (self : ring.prime.Prime) (stream : moulin_core.hash.Stream)
  (bytes : moulin_core.secret.Secret (Array Std.U8 8#usize)) (x : Std.U64)
  (refused : Bool) (room : Std.Usize) :
  Result (moulin_core.hash.Stream × Std.U64 × Bool)
  := do
  loop
    (fun (stream1, bytes1, x1, refused1, room1) =>
      ring.prime.Prime.draw_loop.body self stream1 bytes1 x1 refused1 room1)
    (stream, bytes, x, refused, room)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::draw]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.draw
  (self : ring.prime.Prime) (stream : moulin_core.hash.Stream) :
  Result (Std.U64 × moulin_core.hash.Stream)
  := do
  let a := Array.repeat 8#usize 0#u8
  let bytes ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (stream1, x, refused) ←
    ring.prime.Prime.draw_loop self stream bytes 0#u64 true ring.prime.TRIES
  if refused
  then ok (0#u64, stream1)
  else ok (x, stream1)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::holds]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.holds
  (self : ring.prime.Modulus) (other : ring.prime.Modulus) : Result Bool := do
  let i ← ring.prime.Modulus.first self
  let i1 ← ring.prime.Modulus.first other
  if i <= i1
  then
    let i2 ← ring.prime.Modulus.end other
    let i3 ← ring.prime.Modulus.end self
    ok (i2 <= i3)
  else ok false

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::sub]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.sub
  (self : ring.prime.Prime) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_sub a b)
  let i1 ← lift (UScalar.hcast .I64 i)
  ring.prime.Prime.raise self i1

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::vectors]: loop body 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.Modulus.vectors_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (vectors : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vectors)
  | some g =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let a1 ← ring.prime.PRIMES
    let p1 ← Array.index_usize a1 g
    let vectors1 ←
      alloc.vec.Vec.push vectors
        ({ count, bits := p.bits, modulus := p1.value } :
        moulin_core.pack.Vector)
    ok (cont (iter1, vectors1))

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::vectors]: loop 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.Modulus.vectors_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (vectors : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, vectors1) => ring.prime.Modulus.vectors_loop.body count iter1
      vectors1)
    (iter, vectors)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::vectors]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.vectors
  (self : ring.prime.Modulus) (count : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let i ← ring.prime.Modulus.first self
  let i1 ← ring.prime.Modulus.end self
  ring.prime.Modulus.vectors_loop { start := i, «end» := i1 } count
    (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_mpc::ring::prime::{impl core::clone::Clone for moulin_mpc::ring::prime::Modulus}::clone]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.Insts.CoreCloneClone.clone
  (self : ring.prime.Modulus) : Result ring.prime.Modulus := do
  ok self

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::centre]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.centre
  (self : ring.prime.Prime) (x : Std.U64) : Result Std.I64 := do
  let i ← self.value / 2#u64
  let i1 ← lift (core.num.U64.wrapping_sub i x)
  let i2 ← moulin_core.field.if_negative i1 self.value
  let i3 ← lift (core.num.U64.wrapping_sub x i2)
  ok (UScalar.hcast .I64 i3)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::grow]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.grow
  (self : ring.prime.Prime) (x : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.hcast .I64 x)
  let i1 ← ring.prime.product i self.square
  ring.prime.Prime.shrink self i1

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::of]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.of
  (self : ring.prime.Prime) (x : Std.I64) : Result Std.U64 := do
  let i ← Array.index_usize self.digits 0#usize
  let i1 ← ring.prime.product x i
  ring.prime.Prime.shrink self i1

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::add]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.add
  (self : ring.prime.Prime) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_add a b)
  let i1 ← lift (core.num.U64.wrapping_sub i self.value)
  let i2 ← lift (UScalar.hcast .I64 i1)
  ring.prime.Prime.raise self i2

/-- [moulin_mpc::ring::prime::garner]: loop body 1:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.garner_loop0_loop0.body
  (first : Std.Usize) (g : Std.Usize) (p : Std.U64) (ratio : Std.U64)
  (i : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  if i < g
  then
    let i1 ← lift (UScalar.cast .U128 ratio)
    let a ← ring.prime.PRIMES
    let i2 ← first + i
    let p1 ← Array.index_usize a i2
    let i3 ← p - 2#u64
    let i4 ← ring.prime.power p1.value i3 p
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← i1 * i5
    let i7 ← lift (UScalar.cast .U128 p)
    let i8 ← i6 % i7
    let ratio1 ← lift (UScalar.cast .U64 i8)
    let i9 ← i + 1#usize
    ok (cont (ratio1, i9))
  else ok (done ratio)

/-- [moulin_mpc::ring::prime::garner]: loop 1:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.garner_loop0_loop0
  (first : Std.Usize) (g : Std.Usize) (p : Std.U64) (ratio : Std.U64)
  (i : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (ratio1, i1) => ring.prime.garner_loop0_loop0.body first g p ratio1
      i1)
    (ratio, i)

/-- [moulin_mpc::ring::prime::garner]: loop body 2:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.garner_loop0_loop1.body
  (first : Std.Usize) (g : Std.Usize) (p : Std.U64)
  (ratios : Array (Array Std.U64 4#usize) 4#usize) (ratio : Std.U64)
  (i : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U64 4#usize) 4#usize) × Std.U64 ×
    Std.Usize) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  if i < g
  then
    let (a, index_mut_back) ← Array.index_mut_usize ratios g
    let a1 ← Array.update a i ratio
    let i1 ← lift (UScalar.cast .U128 ratio)
    let a2 ← ring.prime.PRIMES
    let i2 ← first + i
    let p1 ← Array.index_usize a2 i2
    let i3 ← lift (UScalar.cast .U128 p1.value)
    let i4 ← i1 * i3
    let i5 ← lift (UScalar.cast .U128 p)
    let i6 ← i4 % i5
    let ratio1 ← lift (UScalar.cast .U64 i6)
    let i7 ← i + 1#usize
    let a3 := index_mut_back a1
    ok (cont (a3, ratio1, i7))
  else
    if i = 0#usize
    then
      let (a, index_mut_back) ← Array.index_mut_usize ratios g
      let a1 ← Array.update a i ratio
      let i1 ← lift (UScalar.cast .U128 ratio)
      let a2 ← ring.prime.PRIMES
      let i2 ← first + i
      let p1 ← Array.index_usize a2 i2
      let i3 ← lift (UScalar.cast .U128 p1.value)
      let i4 ← i1 * i3
      let i5 ← lift (UScalar.cast .U128 p)
      let i6 ← i4 % i5
      let ratio1 ← lift (UScalar.cast .U64 i6)
      let i7 ← i + 1#usize
      let a3 := index_mut_back a1
      ok (cont (a3, ratio1, i7))
    else ok (done ratios)

/-- [moulin_mpc::ring::prime::garner]: loop 2:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.garner_loop0_loop1
  (first : Std.Usize) (ratios : Array (Array Std.U64 4#usize) 4#usize)
  (g : Std.Usize) (p : Std.U64) (ratio : Std.U64) (i : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (ratios1, ratio1, i1) => ring.prime.garner_loop0_loop1.body first g p
      ratios1 ratio1 i1)
    (ratios, ratio, i)

/-- [moulin_mpc::ring::prime::garner]: loop body 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.garner_loop0.body
  (first : Std.Usize) (count : Std.Usize)
  (before : Array ring.int192.I192 4#usize)
  (ratios : Array (Array Std.U64 4#usize) 4#usize) (value : ring.int192.I192)
  (g : Std.Usize) :
  Result (ControlFlow ((Array ring.int192.I192 4#usize) × (Array (Array Std.U64
    4#usize) 4#usize) × ring.int192.I192 × Std.Usize) ((Array ring.int192.I192
    4#usize) × (Array (Array Std.U64 4#usize) 4#usize) × ring.int192.I192))
  := do
  if g < count
  then
    let a ← ring.prime.PRIMES
    let i ← first + g
    let p ← Array.index_usize a i
    let a1 ← Array.update before g value
    let value1 ← ring.int192.I192.mul_u64 value p.value
    let ratio ← ring.prime.power 2#u64 64#u64 p.value
    let ratio1 ← ring.prime.garner_loop0_loop0 first g p.value ratio 0#usize
    let ratios1 ←
      ring.prime.garner_loop0_loop1 first ratios g p.value ratio1 0#usize
    let g1 ← g + 1#usize
    ok (cont (a1, ratios1, value1, g1))
  else ok (done (before, ratios, value))

/-- [moulin_mpc::ring::prime::garner]: loop 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.garner_loop0
  (first : Std.Usize) (count : Std.Usize)
  (before : Array ring.int192.I192 4#usize)
  (ratios : Array (Array Std.U64 4#usize) 4#usize) (value : ring.int192.I192)
  (g : Std.Usize) :
  Result ((Array ring.int192.I192 4#usize) × (Array (Array Std.U64 4#usize)
    4#usize) × ring.int192.I192)
  := do
  loop
    (fun (before1, ratios1, value1, g1) => ring.prime.garner_loop0.body first
      count before1 ratios1 value1 g1)
    (before, ratios, value, g)

/-- [moulin_mpc::ring::prime::garner]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.garner
  (modulus : ring.prime.Modulus) : Result ring.prime.Garner := do
  let first ← ring.prime.Modulus.first modulus
  let count ← ring.prime.Modulus.count modulus
  let before := Array.repeat 4#usize ring.int192.I192.ZERO
  let a := Array.repeat 4#usize 0#u64
  let ratios := Array.repeat 4#usize a
  let (before1, ratios1, value) ←
    ring.prime.garner_loop0 first count before ratios ring.int192.I192.ONE
      0#usize
  ok { before := before1, ratios := ratios1, value }

/-- [moulin_mpc::ring::prime::GARNER]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.prime.GARNER : Result (Array ring.prime.Garner 4#usize) := do
  let g ← ring.prime.garner ring.prime.Modulus.Q1
  let g1 ← ring.prime.garner ring.prime.Modulus.Q2
  let g2 ← ring.prime.garner ring.prime.Modulus.Q3
  let g3 ← ring.prime.garner ring.prime.Modulus.Rest
  ok (Array.make 4#usize [ g, g1, g2, g3 ])

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::value_of]: loop body 1:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.Modulus.value_of_loop0_loop0.body
  (a : Array (Array Std.U64 4#usize) 4#usize) (digits : Array Std.U64 4#usize)
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize) (rest : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some i =>
    let i1 ← Array.index_usize digits i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a1 ← Array.index_usize a g
    let i3 ← Array.index_usize a1 i
    let i4 ← ring.prime.product i2 i3
    let rest1 ← lift (core.num.I128.wrapping_sub rest i4)
    ok (cont (iter1, rest1))

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::value_of]: loop 1:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.Modulus.value_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 4#usize) (digits : Array Std.U64 4#usize)
  (g : Std.Usize) (rest : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, rest1) => ring.prime.Modulus.value_of_loop0_loop0.body a
      digits g iter1 rest1)
    (iter, rest)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::value_of]: loop body 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.prime.Modulus.value_of_loop0.body
  (self : ring.prime.Modulus) (residues : Array Std.U64 4#usize)
  (garner : ring.prime.Garner) (iter : core.ops.range.Range Std.Usize)
  (digits : Array Std.U64 4#usize) (value : ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × ring.int192.I192) ring.int192.I192)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some g =>
    let i ← Array.index_usize residues g
    let i1 ← lift (UScalar.hcast .I64 i)
    let a ← Array.index_usize garner.ratios g
    let i2 ← Array.index_usize a 0#usize
    let rest ← ring.prime.product i1 i2
    let rest1 ←
      ring.prime.Modulus.value_of_loop0_loop0 { start := 0#usize, «end» := g }
        garner.ratios digits g rest
    let a1 ← ring.prime.PRIMES
    let i3 ← ring.prime.Modulus.first self
    let i4 ← i3 + g
    let p ← Array.index_usize a1 i4
    let i5 ← ring.prime.Prime.shrink p rest1
    let digits1 ← Array.update digits g i5
    let i6 ← Array.index_usize garner.before g
    let i7 ← Array.index_usize digits1 g
    let i8 ← ring.int192.I192.mul_u64 i6 i7
    let value1 ← ring.int192.I192.add value i8
    ok (cont (iter1, digits1, value1))

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::value_of]: loop 0:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.prime.Modulus.value_of_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ring.prime.Modulus)
  (residues : Array Std.U64 4#usize) (garner : ring.prime.Garner)
  (digits : Array Std.U64 4#usize) (value : ring.int192.I192) :
  Result ring.int192.I192
  := do
  loop
    (fun (iter1, digits1, value1) => ring.prime.Modulus.value_of_loop0.body
      self residues garner iter1 digits1 value1)
    (iter, digits, value)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::value_of]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.value_of
  (self : ring.prime.Modulus) (residues : Array Std.U64 4#usize) :
  Result ring.int192.I192
  := do
  let a ← ring.prime.GARNER
  let self1 := read_discriminant self
  let i ← lift (IScalar.hcast .Usize self1)
  let garner ← Array.index_usize a i
  let digits := Array.repeat 4#usize 0#u64
  let i1 ← ring.prime.Modulus.count self
  ring.prime.Modulus.value_of_loop0 { start := 0#usize, «end» := i1 } self
    residues garner digits ring.int192.I192.ZERO

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::value]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.value
  (self : ring.prime.Modulus) : Result ring.int192.I192 := do
  let a ← ring.prime.GARNER
  let self1 := read_discriminant self
  let i ← lift (IScalar.hcast .Usize self1)
  let g ← Array.index_usize a i
  ok g.value

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Modulus}::centre]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.centre
  (self : ring.prime.Modulus) (x : ring.int192.I192) :
  Result ring.int192.I192
  := do
  let m ← ring.prime.Modulus.value self
  let i ← ring.int192.I192.shr m 1#u32
  let i1 ← ring.int192.I192.sub i x
  let i2 ← ring.int192.I192.sign i1
  let i3 ← ring.int192.I192.select i2 m ring.int192.I192.ZERO
  ring.int192.I192.sub x i3

/-- [moulin_mpc::ring::prime::{impl core::cmp::PartialEq<moulin_mpc::ring::prime::Modulus> for moulin_mpc::ring::prime::Modulus}::eq]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.Insts.CoreCmpPartialEqModulus.eq
  (self : ring.prime.Modulus) (other : ring.prime.Modulus) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [moulin_mpc::ring::prime::{moulin_mpc::ring::prime::Prime}::mul]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.mul
  (self : ring.prime.Prime) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.hcast .I64 a)
  let i1 ← ring.prime.Prime.grow self b
  let i2 ← ring.prime.product i i1
  ring.prime.Prime.shrink self i2

/-- [moulin_mpc::ring::prime::FIELD]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.prime.FIELD : Result ring.prime.Prime := do
  let i ← moulin_core.field.P
  ring.prime.Prime.new i

/-- [moulin_mpc::ring::prime::{impl core::clone::Clone for moulin_mpc::ring::prime::Prime}::clone]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Prime.Insts.CoreCloneClone.clone
  (self : ring.prime.Prime) : Result ring.prime.Prime := do
  ok self

/-- Trait implementation: [moulin_mpc::ring::prime::{impl core::clone::Clone for moulin_mpc::ring::prime::Prime}]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.prime.Prime.Insts.CoreCloneClone : core.clone.Clone ring.prime.Prime
  := {
  clone := ring.prime.Prime.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::ring::prime::{impl core::marker::Copy for moulin_mpc::ring::prime::Prime}]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.prime.Prime.Insts.CoreMarkerCopy : core.marker.Copy ring.prime.Prime
  := {
  cloneInst := ring.prime.Prime.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::ring::prime::{impl core::clone::Clone for moulin_mpc::ring::prime::Modulus}]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.prime.Modulus.Insts.CoreCloneClone : core.clone.Clone
  ring.prime.Modulus := {
  clone := ring.prime.Modulus.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::ring::prime::{impl core::marker::Copy for moulin_mpc::ring::prime::Modulus}]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.prime.Modulus.Insts.CoreMarkerCopy : core.marker.Copy
  ring.prime.Modulus := {
  cloneInst := ring.prime.Modulus.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::ring::prime::{impl core::marker::StructuralPartialEq for moulin_mpc::ring::prime::Modulus}]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.prime.Modulus.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq ring.prime.Modulus := {
}

/-- Trait implementation: [moulin_mpc::ring::prime::{impl core::cmp::PartialEq<moulin_mpc::ring::prime::Modulus> for moulin_mpc::ring::prime::Modulus}]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[reducible]
impl_def ring.prime.Modulus.Insts.CoreCmpPartialEqModulus : core.cmp.PartialEq
  ring.prime.Modulus ring.prime.Modulus := {
  eq := ring.prime.Modulus.Insts.CoreCmpPartialEqModulus.eq
  ne := core.cmp.PartialEq.ne.trait_default
    ring.prime.Modulus.Insts.CoreCmpPartialEqModulus
}

/-- [moulin_mpc::ring::prime::{impl core::cmp::Eq for moulin_mpc::ring::prime::Modulus}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/ring/prime.rs' -/
def _root_.moulin_mpc.ring.prime.Modulus.Insts.CoreCmpEq.assert_fields_are_eq
  (self : ring.prime.Modulus) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::ring::prime::{impl core::cmp::Eq for moulin_mpc::ring::prime::Modulus}]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.prime.Modulus.Insts.CoreCmpEq : core.cmp.Eq ring.prime.Modulus := {
  partialEqInst := ring.prime.Modulus.Insts.CoreCmpPartialEqModulus
  assert_fields_are_eq :=
    ring.prime.Modulus.Insts.CoreCmpEq.assert_fields_are_eq
}

end moulin_mpc
