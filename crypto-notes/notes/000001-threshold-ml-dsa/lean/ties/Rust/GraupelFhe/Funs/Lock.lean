-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
import Rust.GraupelFhe.Funs.Kernel
import Rust.GraupelFhe.Funs.Opening
import Rust.GraupelFhe.Funs.OpeningPublic
import Rust.GraupelFhe.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::lock::LOCK_KEYS]
    Source: 'graupel/fhe/src/lock.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.lock.LOCK_KEYS : Std.Usize := 5#usize

/-- [graupel_fhe::lock::SPECIAL]
    Source: 'graupel/fhe/src/lock.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.lock.SPECIAL : Std.Usize := 2#usize

/-- [graupel_fhe::lock::WIDE]
    Source: 'graupel/fhe/src/lock.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.lock.WIDE : Result Std.Usize := opening.LIMBS + lock.SPECIAL

/-- [graupel_fhe::lock::DIGIT]
    Source: 'graupel/fhe/src/lock.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.lock.DIGIT : Std.Usize := 3#usize

/-- [graupel_fhe::lock::LOW]
    Source: 'graupel/fhe/src/lock.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.lock.LOW : Result Std.U128 := do let i ← 1#u128 <<< 30#i32
                                                        i - 1#u128

/-- [graupel_fhe::lock::product_but]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.product_but_loop.body
  (primes : Slice Std.U64) (skip : Std.Usize) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (product : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some i =>
    if i != skip
    then
      let i1 ← Slice.index_usize primes i
      let i2 ← i1 % p
      let product1 ← kernel.mulm product i2 p
      ok (cont (iter1, product1))
    else ok (cont (iter1, product))

/-- [graupel_fhe::lock::product_but]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.product_but_loop
  (iter : core.ops.range.Range Std.Usize) (primes : Slice Std.U64)
  (skip : Std.Usize) (p : Std.U64) (product : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, product1) => lock.product_but_loop.body primes skip p iter1
      product1)
    (iter, product)

/-- [graupel_fhe::lock::product_but]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.product_but
  (primes : Slice Std.U64) (skip : Std.Usize) (start : Std.U64) (p : Std.U64) :
  Result Std.U64
  := do
  let i := Slice.len primes
  lock.product_but_loop { start := 0#usize, «end» := i } primes skip p start

/-- [graupel_fhe::lock::wide_constants]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.wide_constants_loop0.body
  {K : Std.Usize} (primes : Array Std.U64 K)
  (iter : core.ops.range.Range Std.Usize) (q : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some i =>
    let i1 ← Array.index_usize primes i
    let i2 ← lift (UScalar.cast .U128 i1)
    let q1 ← q * i2
    ok (cont (iter1, q1))

/-- [graupel_fhe::lock::wide_constants]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.wide_constants_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (primes : Array Std.U64 K) (q : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, q1) => lock.wide_constants_loop0.body primes iter1 q1)
    (iter, q)

/-- [graupel_fhe::lock::wide_constants]: loop body 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.wide_constants_loop1.body
  {K : Std.Usize} (primes : Array Std.U64 K) (q : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (others : Array (Array Std.U64 2#usize) K)
  (thresholds : Array (Array Std.U64 2#usize) K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    2#usize) K) × (Array (Array Std.U64 2#usize) K)) ((Array (Array Std.U64
    2#usize) K) × (Array (Array Std.U64 2#usize) K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (others, thresholds))
  | some i =>
    let i1 ← Array.index_usize primes i
    let i2 ← lift (UScalar.cast .U128 i1)
    let other ← q / i2
    let i3 ← lift (UScalar.cast .U128 i)
    let i4 ← i3 + 1#u128
    let i5 ← i4 * q
    let i6 ← q / 2#u128
    let threshold ← i5 - i6
    let i7 ← other >>> 30#i32
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← lock.LOW
    let i10 ← lift (other &&& i9)
    let i11 ← lift (UScalar.cast .U64 i10)
    let a ←
      Array.update others i (Array.make 2#usize [ i8, i11 ] : Array Std.U64
        2#usize)
    let i12 ← threshold >>> 30#i32
    let i13 ← lift (UScalar.cast .U64 i12)
    let i14 ← lock.LOW
    let i15 ← lift (threshold &&& i14)
    let i16 ← lift (UScalar.cast .U64 i15)
    let a1 ←
      Array.update thresholds i (Array.make 2#usize [ i13, i16 ] : Array
        Std.U64 2#usize)
    ok (cont (iter1, a, a1))

/-- [graupel_fhe::lock::wide_constants]: loop 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.wide_constants_loop1
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (primes : Array Std.U64 K) (q : Std.U128)
  (others : Array (Array Std.U64 2#usize) K)
  (thresholds : Array (Array Std.U64 2#usize) K) :
  Result ((Array (Array Std.U64 2#usize) K) × (Array (Array Std.U64 2#usize)
    K))
  := do
  loop
    (fun (iter1, others1, thresholds1) => lock.wide_constants_loop1.body primes
      q iter1 others1 thresholds1)
    (iter, others, thresholds)

/-- [graupel_fhe::lock::wide_constants]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.wide_constants
  {K : Std.Usize} (primes : Array Std.U64 K) :
  Result ((Array (Array Std.U64 2#usize) K) × (Array (Array Std.U64 2#usize)
    K))
  := do
  let q ←
    lock.wide_constants_loop0 { start := 0#usize, «end» := K } primes 1#u128
  let a := Array.repeat 2#usize 0#u64
  let others := Array.repeat K a
  let a1 := Array.repeat 2#usize 0#u64
  let thresholds := Array.repeat K a1
  lock.wide_constants_loop1 { start := 0#usize, «end» := K } primes q others
    thresholds

/-- [graupel_fhe::lock::multiple]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.multiple_loop0.body
  {K : Std.Usize} (y : Slice Std.U32) (j : Std.Usize)
  (others : Array (Array Std.U64 2#usize) K)
  (iter : core.ops.range.Range Std.Usize) (high : Std.U64) (low : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some i =>
    let i1 ← opening.DEGREE
    let i2 ← i * i1
    let i3 ← i2 + j
    let i4 ← Slice.index_usize y i3
    let y1 ← lift (UScalar.cast .U64 i4)
    let a ← Array.index_usize others i
    let i5 ← Array.index_usize a 0#usize
    let i6 ← y1 * i5
    let high1 ← high + i6
    let a1 ← Array.index_usize others i
    let i7 ← Array.index_usize a1 1#usize
    let i8 ← y1 * i7
    let low1 ← low + i8
    ok (cont (iter1, high1, low1))

/-- [graupel_fhe::lock::multiple]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.multiple_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U32)
  (j : Std.Usize) (others : Array (Array Std.U64 2#usize) K) (high : Std.U64)
  (low : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, high1, low1) => lock.multiple_loop0.body y j others iter1
      high1 low1)
    (iter, high, low)

/-- [graupel_fhe::lock::multiple]: loop body 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.multiple_loop1.body
  {K : Std.Usize} (thresholds : Array (Array Std.U64 2#usize) K)
  (high : Std.U64) (low : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← Array.index_usize thresholds i
    let i1 ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize thresholds i
    let i2 ← Array.index_usize a1 1#usize
    let i3 ← lift (UScalar.cast_fromBool .U64 (low < i2))
    let i4 ← i1 + i3
    let i5 ← lift (UScalar.cast_fromBool .U32 (high >= i4))
    let v1 ← v + i5
    ok (cont (iter1, v1))

/-- [graupel_fhe::lock::multiple]: loop 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.multiple_loop1
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (thresholds : Array (Array Std.U64 2#usize) K) (high : Std.U64)
  (low : Std.U64) (v : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, v1) => lock.multiple_loop1.body thresholds high low iter1 v1)
    (iter, v)

/-- [graupel_fhe::lock::multiple]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.multiple
  {K : Std.Usize} (y : Slice Std.U32) (j : Std.Usize)
  (others : Array (Array Std.U64 2#usize) K)
  (thresholds : Array (Array Std.U64 2#usize) K) :
  Result Std.U32
  := do
  let (high, low) ←
    lock.multiple_loop0 { start := 0#usize, «end» := K } y j others 0#u64 0#u64
  let i ← low >>> 30#i32
  let high1 ← high + i
  let i1 ← lock.LOW
  let i2 ← lift (UScalar.cast .U64 i1)
  let low1 ← lift (low &&& i2)
  lock.multiple_loop1 { start := 0#usize, «end» := K } thresholds high1 low1
    0#u32

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::new]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Centred.new_loop.body
  {K : Std.Usize} (others : Array (Array Std.U64 2#usize) K)
  (thresholds : Array (Array Std.U64 2#usize) K)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some j =>
    let s := alloc.vec.Vec.deref terms
    let v ← lock.multiple s j others thresholds
    let terms1 ← alloc.vec.Vec.push terms v
    ok (cont (iter1, terms1))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::new]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Centred.new_loop
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec Std.U32) (others : Array (Array Std.U64 2#usize) K)
  (thresholds : Array (Array Std.U64 2#usize) K) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, terms1) => lock.Centred.new_loop.body others thresholds iter1
      terms1)
    (iter, terms)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::new]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Centred.new
  {K : Std.Usize} (primes : Array Std.U64 K) (terms : alloc.vec.Vec Std.U32) :
  Result (lock.Centred K)
  := do
  let (others, thresholds) ← lock.wide_constants primes
  let i ← opening.DEGREE
  let terms1 ←
    lock.Centred.new_loop { start := 0#usize, «end» := i } terms others
      thresholds
  ok { primes, terms := terms1 }

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::from_slots]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Centred.from_slots_loop0.body
  {K : Std.Usize} (limbs : Slice opening.public.PublicLimb) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (primes : Array Std.U64 K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 K))
    (Array Std.U64 K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done primes)
  | some i =>
    let i1 ← first + i
    let pl ← Slice.index_usize limbs i1
    let i2 ← kernel.Kernel.p pl.whole
    let a ← Array.update primes i i2
    ok (cont (iter1, a))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::from_slots]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Centred.from_slots_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (limbs : Slice opening.public.PublicLimb) (first : Std.Usize)
  (primes : Array Std.U64 K) :
  Result (Array Std.U64 K)
  := do
  loop
    (fun (iter1, primes1) => lock.Centred.from_slots_loop0.body limbs first
      iter1 primes1)
    (iter, primes)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::from_slots]: loop body 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Centred.from_slots_loop1.body
  {K : Std.Usize} (limbs : Slice opening.public.PublicLimb) (first : Std.Usize)
  (primes : Array Std.U64 K) (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let i1 ← first + i
    let pl ← Slice.index_usize limbs i1
    let s ← lift (Array.to_slice primes)
    let i2 ← kernel.Kernel.r pl.whole
    let i3 ← Array.index_usize primes i
    let i4 ← lock.product_but s i i2 i3
    let i5 ← Array.index_usize primes i
    let scale ← kernel.invm i4 i5
    let i6 ← opening.DEGREE
    let i7 ← i * i6
    let i8 ← i + 1#usize
    let i9 ← opening.DEGREE
    let i10 ← i8 * i9
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) terms { start := i7, «end» := i10 }
    let s2 ← kernel.Kernel.intt pl.whole s1 scale
    let terms1 := index_mut_back s2
    ok (cont (iter1, terms1))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::from_slots]: loop 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Centred.from_slots_loop1
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (limbs : Slice opening.public.PublicLimb) (first : Std.Usize)
  (primes : Array Std.U64 K) (terms : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, terms1) => lock.Centred.from_slots_loop1.body limbs first
      primes iter1 terms1)
    (iter, terms)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::from_slots]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Centred.from_slots
  (K : Std.Usize) (limbs : Slice opening.public.PublicLimb) (first : Std.Usize)
  (slots : Slice Std.U32) :
  Result (lock.Centred K)
  := do
  let primes := Array.repeat K 0#u64
  let i ← K + 1#usize
  let i1 ← opening.DEGREE
  let i2 ← i * i1
  let terms := alloc.vec.Vec.with_capacity Std.U32 i2
  let terms1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 terms slots
  let primes1 ←
    lock.Centred.from_slots_loop0 { start := 0#usize, «end» := K } limbs first
      primes
  let terms2 ←
    lock.Centred.from_slots_loop1 { start := 0#usize, «end» := K } limbs first
      primes1 terms1
  lock.Centred.new primes1 terms2

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::on]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Centred.on_loop.body
  {K : Std.Usize} (self : lock.Centred K) (p : Std.U64) (r : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) ((lock.Centred K) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, factors))
  | some i =>
    let s ← lift (Array.to_slice self.primes)
    let i1 ← lock.product_but s i r p
    let factors1 ← alloc.vec.Vec.push factors i1
    ok (cont (iter1, factors1))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::on]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Centred.on_loop
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lock.Centred K) (p : Std.U64) (r : Std.U64)
  (factors : alloc.vec.Vec Std.U64) :
  Result ((lock.Centred K) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, factors1) => lock.Centred.on_loop.body self p r iter1
      factors1)
    (iter, factors)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Centred<K>}::on]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Centred.on
  {K : Std.Usize} (self : lock.Centred K) (limb : opening.public.PublicLimb)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let p ← kernel.Kernel.p limb.whole
  let r ← kernel.Kernel.r limb.whole
  let i ← K + 1#usize
  let factors := alloc.vec.Vec.with_capacity Std.U64 i
  let (self1, factors1) ←
    lock.Centred.on_loop { start := 0#usize, «end» := K } self p r factors
  let s ← lift (Array.to_slice self1.primes)
  let i1 ← lock.product_but s K r p
  let i2 ← p - i1
  let factors2 ← alloc.vec.Vec.push factors1 i2
  let s1 := alloc.vec.Vec.deref self1.terms
  let s2 := alloc.vec.Vec.deref factors2
  let i3 ← opening.DEGREE
  let out1 ← kernel.Kernel.lincomb_strided limb.whole out s1 i3 s2
  kernel.Kernel.ntt limb.whole out1

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::from_rows]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Lock.from_rows_loop.body
  (limbs : alloc.vec.Vec opening.public.PublicLimb)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some «at» =>
    let i ← lock.WIDE
    let i1 ← «at» % i
    let pl ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        opening.public.PublicLimb) limbs i1
    let i2 ← opening.DEGREE
    let i3 ← «at» * i2
    let i4 ← «at» + 1#usize
    let i5 ← opening.DEGREE
    let i6 ← i4 * i5
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) rows { start := i3, «end» := i6 }
    let s1 ← kernel.Kernel.ntt pl.whole s
    let rows1 := index_mut_back s1
    let i7 ← opening.DEGREE
    let i8 ← «at» * i7
    let i9 ← «at» + 1#usize
    let i10 ← opening.DEGREE
    let i11 ← i9 * i10
    let (s2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) rows1 { start := i8, «end» := i11 }
    let i12 ← kernel.Kernel.r pl.whole
    let s3 ← kernel.Kernel.smul pl.whole s2 i12
    let rows2 := index_mut_back1 s3
    ok (cont (iter1, rows2))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::from_rows]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Lock.from_rows_loop
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U32)
  (limbs : alloc.vec.Vec opening.public.PublicLimb) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rows1) => lock.Lock.from_rows_loop.body limbs iter1 rows1)
    (iter, rows)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::from_rows]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Lock.from_rows (rows : alloc.vec.Vec Std.U32) : Result lock.Lock := do
  let pr ← opening.public.PublicRing.new
  let i := alloc.vec.Vec.len rows
  let i1 ← opening.DEGREE
  let i2 ← i / i1
  let rows1 ←
    lock.Lock.from_rows_loop { start := 0#usize, «end» := i2 } rows pr
  ok { limbs := pr, rows := rows1 }

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::append_digit]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Lock.append_digit_loop0.body
  (self : lock.Lock) (half : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (digit : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (lock.Lock × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, digit))
  | some i =>
    let pl ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        opening.public.PublicLimb) self.limbs i
    let i1 ← opening.DEGREE
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← opening.DEGREE
    let i5 ← i3 * i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) half { start := i2, «end» := i5 }
    let i6 ← opening.DEGREE
    let i7 ← i * i6
    let i8 ← i + 1#usize
    let i9 ← opening.DEGREE
    let i10 ← i8 * i9
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) digit { start := i7, «end» := i10 }
    let s2 ← opening.public.PublicLimb.to_own_order pl s s1
    let digit1 := index_mut_back s2
    ok (cont (iter1, digit1))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::append_digit]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Lock.append_digit_loop0
  (iter : core.ops.range.Range Std.Usize) (self : lock.Lock)
  (half : Slice Std.U32) (digit : alloc.vec.Vec Std.U32) :
  Result (lock.Lock × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, digit1) => lock.Lock.append_digit_loop0.body self half iter1
      digit1)
    (iter, digit)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::append_digit]: loop body 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Lock.append_digit_loop1.body
  (v : alloc.vec.Vec opening.public.PublicLimb) (first : Std.Usize)
  (centred : lock.Centred 3#usize) (iter : core.ops.range.Range Std.Usize)
  (digit : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digit)
  | some i =>
    if i < first
    then
      let pl ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          opening.public.PublicLimb) v i
      let i1 ← opening.DEGREE
      let i2 ← i * i1
      let i3 ← i + 1#usize
      let i4 ← opening.DEGREE
      let i5 ← i3 * i4
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) digit { start := i2, «end» := i5 }
      let s1 ← lock.Centred.on centred pl s
      let digit1 := index_mut_back s1
      ok (cont (iter1, digit1))
    else
      let i1 ← first + lock.DIGIT
      if i >= i1
      then
        let pl ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            opening.public.PublicLimb) v i
        let i2 ← opening.DEGREE
        let i3 ← i * i2
        let i4 ← i + 1#usize
        let i5 ← opening.DEGREE
        let i6 ← i4 * i5
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U32) digit { start := i3, «end» := i6 }
        let s1 ← lock.Centred.on centred pl s
        let digit1 := index_mut_back s1
        ok (cont (iter1, digit1))
      else ok (cont (iter1, digit))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::append_digit]: loop 1:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Lock.append_digit_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec opening.public.PublicLimb) (first : Std.Usize)
  (digit : alloc.vec.Vec Std.U32) (centred : lock.Centred 3#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, digit1) => lock.Lock.append_digit_loop1.body v first centred
      iter1 digit1)
    (iter, digit)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::append_digit]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Lock.append_digit
  (self : lock.Lock) (half : Slice Std.U32) (g : Std.Usize)
  (digits : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let first ← lock.DIGIT * g
  let i ← lock.WIDE
  let i1 ← opening.DEGREE
  let i2 ← i * i1
  let digit ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let i3 ← first + lock.DIGIT
  let (self1, digit1) ←
    lock.Lock.append_digit_loop0 { start := first, «end» := i3 } self half
      digit
  let i4 ← opening.DEGREE
  let i5 ← first * i4
  let i6 ← first + lock.DIGIT
  let i7 ← opening.DEGREE
  let i8 ← i6 * i7
  let own ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
      digit1 { start := i5, «end» := i8 }
  let s := alloc.vec.Vec.deref self1.limbs
  let centred ← lock.Centred.from_slots 3#usize s first own
  let i9 ← lock.WIDE
  let digit2 ←
    lock.Lock.append_digit_loop1 { start := 0#usize, «end» := i9 } self1.limbs
      first digit1 centred
  let s1 := alloc.vec.Vec.deref digit2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU32 digits s1

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::digits]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Lock.digits
  (self : lock.Lock) (ct1 : opening.Ciphertext) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← lock.WIDE
  let i1 ← 4#usize * i
  let i2 ← opening.DEGREE
  let i3 ← i1 * i2
  let digits := alloc.vec.Vec.with_capacity Std.U32 i3
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) ct1.c0
  let s := alloc.vec.Vec.deref v
  let digits1 ← lock.Lock.append_digit self s 0#usize digits
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) ct1.c0
  let s1 := alloc.vec.Vec.deref v1
  let digits2 ← lock.Lock.append_digit self s1 1#usize digits1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) ct1.c1
  let s2 := alloc.vec.Vec.deref v2
  let digits3 ← lock.Lock.append_digit self s2 0#usize digits2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) ct1.c1
  let s3 := alloc.vec.Vec.deref v3
  lock.Lock.append_digit self s3 1#usize digits3

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::divided]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Lock.divided_loop.body
  (v : alloc.vec.Vec opening.public.PublicLimb) (rest : lock.Centred 2#usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U32)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (moved : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    Std.U32)) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let limb ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        opening.public.PublicLimb) v i
    let pl ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        opening.public.PublicLimb) v i
    let p ← kernel.Kernel.p pl.whole
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut moved)
    let s1 ← lock.Centred.on rest limb s
    let i1 ← opening.DEGREE
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← opening.DEGREE
    let i5 ← i3 * i4
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := i2, «end» := i5 }
    let moved1 := deref_mut_back s1
    let s3 := alloc.vec.Vec.deref moved1
    let s4 ← kernel.Kernel.sub limb.whole s2 s3
    let x1 := index_mut_back s4
    let i6 ← opening.DEGREE
    let i7 ← i * i6
    let i8 ← i + 1#usize
    let i9 ← opening.DEGREE
    let i10 ← i8 * i9
    let (s5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x1 { start := i7, «end» := i10 }
    let s6 ← lift (Array.to_slice rest.primes)
    let i11 ← lock.product_but s6 lock.SPECIAL 1#u64 p
    let i12 ← kernel.invm i11 p
    let s7 ← kernel.Kernel.smul limb.whole s5 i12
    let x2 := index_mut_back1 s7
    let i13 ← opening.DEGREE
    let i14 ← i * i13
    let i15 ← i + 1#usize
    let i16 ← opening.DEGREE
    let i17 ← i15 * i16
    let s8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        x2 { start := i14, «end» := i17 }
    let (v1, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i18 ← opening.DEGREE
    let i19 ← i * i18
    let i20 ← i + 1#usize
    let i21 ← opening.DEGREE
    let i22 ← i20 * i21
    let (s9, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v1 { start := i19, «end» := i22 }
    let s10 ← opening.public.PublicLimb.to_common_order limb s8 s9
    let v2 := index_mut_back2 s10
    let out1 := deref_mut_back1 v2
    ok (cont (iter1, x2, out1, moved1))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::divided]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Lock.divided_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec opening.public.PublicLimb) (x : alloc.vec.Vec Std.U32)
  (rest : lock.Centred 2#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (moved : alloc.vec.Vec Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, x1, out1, moved1) => lock.Lock.divided_loop.body v rest iter1
      x1 out1 moved1)
    (iter, x, out, moved)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::divided]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Lock.divided
  (self : lock.Lock) (x : alloc.vec.Vec Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let s := alloc.vec.Vec.deref self.limbs
  let i ← opening.DEGREE
  let i1 ← opening.LIMBS * i
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) x { start := i1 }
  let rest ← lock.Centred.from_slots 2#usize s opening.LIMBS s1
  let i2 ← opening.DEGREE
  let i3 ← opening.LIMBS * i2
  let out ← opening.zeros i3
  let i4 ← opening.DEGREE
  let moved ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
  lock.Lock.divided_loop { start := 0#usize, «end» := opening.LIMBS }
    self.limbs x rest out moved

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::add_products]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Lock.add_products_loop.body
  (self : lock.Lock) (digits : Slice Std.U32) (key : Std.Usize)
  (half : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i1 ← lock.WIDE
    let i2 ← g * i1
    let i3 ← i2 + i
    let i4 ← opening.DEGREE
    let digit ← i3 * i4
    let i5 ← 4#usize * key
    let i6 ← i5 + g
    let i7 ← i6 * 2#usize
    let i8 ← i7 + half
    let i9 ← lock.WIDE
    let i10 ← i8 * i9
    let i11 ← i10 + i
    let i12 ← opening.DEGREE
    let row ← i11 * i12
    let pl ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        opening.public.PublicLimb) self.limbs i
    let i13 ← opening.DEGREE
    let i14 ← digit + i13
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) digits { start := digit, «end» := i14 }
    let i15 ← opening.DEGREE
    let i16 ← row + i15
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        self.rows { start := row, «end» := i16 }
    let out1 ← kernel.Kernel.mac pl.whole out s s1
    ok (cont (iter1, out1))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::add_products]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Lock.add_products_loop
  (iter : core.ops.range.Range Std.Usize) (self : lock.Lock)
  (out : Slice Std.U32) (digits : Slice Std.U32) (key : Std.Usize)
  (half : Std.Usize) (i : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => lock.Lock.add_products_loop.body self digits key half
      i iter1 out1)
    (iter, out)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::add_products]:
    Source: 'graupel/fhe/src/lock.rs' -/
@[reducible]
def _root_.graupel_fhe.lock.Lock.add_products
  (self : lock.Lock) (out : Slice Std.U32) (digits : Slice Std.U32)
  (key : Std.Usize) (half : Std.Usize) (i : Std.Usize) :
  Result (Slice Std.U32)
  := do
  lock.Lock.add_products_loop { start := 0#usize, «end» := 4#usize } self out
    digits key half i

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::half]: loop body 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.lock.Lock.half_loop.body
  (self : lock.Lock) (digits : Slice Std.U32) (key : Std.Usize)
  (half : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← opening.DEGREE
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← opening.DEGREE
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) sum { start := i2, «end» := i5 }
    let s1 ← lock.Lock.add_products self s digits key half i
    let sum1 := index_mut_back s1
    ok (cont (iter1, sum1))

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::half]: loop 0:
    Source: 'graupel/fhe/src/lock.rs' -/
@[rust_loop]
def _root_.graupel_fhe.lock.Lock.half_loop
  (iter : core.ops.range.Range Std.Usize) (self : lock.Lock)
  (digits : Slice Std.U32) (key : Std.Usize) (half : Std.Usize)
  (sum : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sum1) => lock.Lock.half_loop.body self digits key half iter1
      sum1)
    (iter, sum)

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::half]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Lock.half
  (self : lock.Lock) (digits : Slice Std.U32) (key : Std.Usize)
  (half : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← lock.WIDE
  let i1 ← opening.DEGREE
  let i2 ← i * i1
  let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let i3 ← lock.WIDE
  let sum1 ←
    lock.Lock.half_loop { start := 0#usize, «end» := i3 } self digits key half
      sum
  lock.Lock.divided self sum1

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::product]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Lock.product
  (self : lock.Lock) (digits : Slice Std.U32) (key : Std.Usize) (both : Bool) :
  Result opening.Ciphertext
  := do
  let c0 ←
    if both
    then lock.Lock.half self digits key 0#usize
    else opening.zeros 0#usize
  let z ← lock.Lock.half self digits key 1#usize
  ok { c0, c1 := z }

/-- [graupel_fhe::lock::{graupel_fhe::lock::Lock}::products]:
    Source: 'graupel/fhe/src/lock.rs' -/
def _root_.graupel_fhe.lock.Lock.products
  (self : lock.Lock) (delta : opening.Ciphertext) (reject : opening.Ciphertext)
  (first : Bool) :
  Result (Array opening.Ciphertext 5#usize)
  := do
  let of_delta ← lock.Lock.digits self delta
  let of_reject ← lock.Lock.digits self reject
  let s := alloc.vec.Vec.deref of_delta
  let c ← lock.Lock.product self s 0#usize first
  let s1 := alloc.vec.Vec.deref of_delta
  let c1 ← lock.Lock.product self s1 1#usize first
  let s2 := alloc.vec.Vec.deref of_delta
  let c2 ← lock.Lock.product self s2 2#usize first
  let s3 := alloc.vec.Vec.deref of_delta
  let c3 ← lock.Lock.product self s3 3#usize first
  let s4 := alloc.vec.Vec.deref of_reject
  let c4 ← lock.Lock.product self s4 4#usize first
  ok (Array.make 5#usize [ c, c1, c2, c3, c4 ])

end graupel_fhe
