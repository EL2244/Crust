-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Fips
import Rust.Graupel.Funs.PickCosines
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::pick::ROUNDED]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.ROUNDED : Result Std.U64 := 1#u64 <<< 14#i32

/-- [graupel::pick::RECIPROCAL]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.RECIPROCAL : Result Std.U64 := do
  let i ← 1#u64 <<< 63#i32
  let i1 ← fips.Q
  let i2 ← 2#u64 * i1
  let i3 ← i / i2
  i3 + 1#u64

/-- [graupel::pick::MASK]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.MASK : Result Std.U16 := do
  let i ← pick.ROUNDED
  let i1 ← lift (UScalar.cast .U16 i)
  i1 - 1#u16

/-- [graupel::pick::round_w]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.round_w (w : Std.U64) : Result Std.U16 := do
  let i ← w <<< 15#i32
  let i1 ← fips.Q
  let n ← lift (core.num.U64.wrapping_add i i1)
  let i2 ← lift (UScalar.cast .U128 n)
  let i3 ← pick.RECIPROCAL
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← lift (core.num.U128.wrapping_mul i2 i4)
  let i6 ← i5 >>> 63#i32
  let i7 ← lift (UScalar.cast .U16 i6)
  let i8 ← pick.MASK
  ok (i7 &&& i8)

/-- [graupel::pick::N]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.graupel.pick.N : Std.Usize := 256#usize

/-- [graupel::pick::turns]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.turns_loop.body
  (a : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U16 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    768#usize)) (Array Std.U16 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← n % pick.N
    let i1 ← Array.index_usize a i
    let x ← lift (UScalar.cast .U64 i1)
    let i2 ← n / pick.N
    let (iter2, x1) ←
      if i2 = 1#usize
      then ok (iter1, x)
      else
        do
        let i3 ← if x = 0#u64
                 then ok x
                 else do
                      let i4 ← fips.Q
                      i4 - x
        ok (iter1, i3)
    let i3 ← pick.round_w x1
    let a1 ← Array.update out n i3
    ok (cont (iter2, a1))

/-- [graupel::pick::turns]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.turns_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (out : Array Std.U16 768#usize) :
  Result (Array Std.U16 768#usize)
  := do
  loop
    (fun (iter1, out1) => pick.turns_loop.body a iter1 out1)
    (iter, out)

/-- [graupel::pick::turns]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.turns
  (a : Array Std.U32 256#usize) : Result (Array Std.U16 768#usize) := do
  let out := Array.repeat 768#usize 0#u16
  let i ← 3#usize * pick.N
  pick.turns_loop { start := 0#usize, «end» := i } a out

/-- [graupel::pick::ROWS]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.ROWS : Result Std.Usize := do let i ← fips.LEN_K
                                                      i / pick.N

/-- [graupel::pick::{graupel::pick::Offsets}::new]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.Offsets.new_loop.body
  (key1 : fips.PublicKey) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 768#usize))) (alloc.vec.Vec (Array Std.U16 768#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some «at» =>
    let i ← pick.ROWS
    let i1 ← «at» % i
    let i2 ← pick.ROWS
    let i3 ← «at» / i2
    let a ← fips.PublicKey.entry key1 i1 i3
    let a1 ← pick.turns a
    let entries1 ← alloc.vec.Vec.push entries a1
    ok (cont (iter1, entries1))

/-- [graupel::pick::{graupel::pick::Offsets}::new]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.Offsets.new_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : fips.PublicKey)
  (entries : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 768#usize))
  := do
  loop
    (fun (iter1, entries1) => pick.Offsets.new_loop.body key1 iter1 entries1)
    (iter, entries)

/-- [graupel::pick::{graupel::pick::Offsets}::new]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.Offsets.new (key1 : fips.PublicKey) : Result pick.Offsets := do
  let i ← pick.ROWS
  let i1 ← 2#usize * i
  let entries := alloc.vec.Vec.with_capacity (Array Std.U16 768#usize) i1
  let i2 ← pick.ROWS
  let i3 ← 2#usize * i2
  let entries1 ←
    pick.Offsets.new_loop { start := 0#usize, «end» := i3 } key1 entries
  ok { entries := entries1 }

/-- [graupel::pick::RANGE]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.RANGE : Result Std.U16 := 1#u16 <<< 10#i32

/-- [graupel::pick::HALF]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.HALF : Result Std.U16 := do let i ← pick.RANGE
                                                    i / 2#u16

/-- [graupel::pick::high_bits]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.high_bits_loop.body
  (moved : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some m =>
    let i ← Slice.index_usize moved m
    let i1 ← pick.HALF
    let i2 ← lift (core.num.U16.wrapping_add i i1)
    let i3 ← pick.MASK
    let i4 ← lift (i2 &&& i3)
    let i5 ← pick.RANGE
    let i6 ← i4 / i5
    let i7 ← lift (UScalar.hcast .I64 i6)
    let w11 ← alloc.vec.Vec.push w1 i7
    ok (cont (iter1, w11))

/-- [graupel::pick::high_bits]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.high_bits_loop
  (iter : core.ops.range.Range Std.Usize) (moved : Slice Std.U16)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, w11) => pick.high_bits_loop.body moved iter1 w11)
    (iter, w1)

/-- [graupel::pick::high_bits]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.high_bits
  (moved : Slice Std.U16) : Result (alloc.vec.Vec Std.I64) := do
  let i ← fips.LEN_K
  let w1 := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 ← fips.LEN_K
  pick.high_bits_loop { start := 0#usize, «end» := i1 } moved w1

/-- [graupel::pick::weight]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.weight_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (weight : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some k =>
    let i ← Array.index_usize c k
    if i != 0#i64
    then let weight1 ← weight + 1#usize
         ok (cont (iter1, weight1))
    else ok (cont (iter1, weight))

/-- [graupel::pick::weight]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.weight_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (weight : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, weight1) => pick.weight_loop.body c iter1 weight1)
    (iter, weight)

/-- [graupel::pick::weight]:
    Source: 'graupel/core/src/pick.rs' -/
@[reducible]
def _root_.graupel.pick.weight (c : Array Std.I64 256#usize) : Result Std.Usize := do
  pick.weight_loop { start := 0#usize, «end» := pick.N } c 0#usize

/-- [graupel::pick::LARGEST]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.graupel.pick.LARGEST : Std.I64 := 12#i64

/-- [graupel::pick::small]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.small_loop.body
  (e : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (small : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some k =>
    if small
    then
      let i ← -. pick.LARGEST
      let i1 ← Array.index_usize e k
      if i <= i1
      then let i2 ← Array.index_usize e k
           ok (cont (iter1, i2 <= pick.LARGEST))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [graupel::pick::small]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.small_loop
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I64 128#usize)
  (small : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, small1) => pick.small_loop.body e iter1 small1)
    (iter, small)

/-- [graupel::pick::small]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.small (e : Array Std.I64 128#usize) : Result Bool := do
  let i ← pick.N / 2#usize
  pick.small_loop { start := 0#usize, «end» := i } e true

/-- [graupel::pick::energy]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.energy_loop.body
  (e : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize e k
    let i1 ← Array.index_usize e k
    let i2 ← i * i1
    let sum1 ← sum + i2
    ok (cont (iter1, sum1))

/-- [graupel::pick::energy]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.energy_loop
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I64 128#usize)
  (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => pick.energy_loop.body e iter1 sum1)
    (iter, sum)

/-- [graupel::pick::energy]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.energy (e : Array Std.I64 128#usize) : Result Std.I64 := do
  let i ← pick.N / 2#usize
  pick.energy_loop { start := 1#usize, «end» := i } e 0#i64

/-- [graupel::pick::add_cosines]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.add_cosines_loop.body
  (a : Std.I64) (i : Std.Usize) («by» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let i1 ← 2#usize * j
    let i2 ← i1 + 1#usize
    let i3 ← i2 * i
    let i4 ← i3 + «by»
    let i5 ← 2#usize * pick.N
    let i6 ← i4 % i5
    let i7 ← Array.index_usize pick.cosines.COSINES i6
    let i8 ← a * i7
    let i9 ← Array.index_usize sums j
    let i10 ← i9 + i8
    let a1 ← Array.update sums j i10
    ok (cont (iter1, a1))

/-- [graupel::pick::add_cosines]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.add_cosines_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.I64) (i : Std.Usize)
  («by» : Std.Usize) (sums : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, sums1) => pick.add_cosines_loop.body a i «by» iter1 sums1)
    (iter, sums)

/-- [graupel::pick::add_cosines]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.add_cosines
  (a : Std.I64) (i : Std.Usize) («by» : Std.Usize)
  (sums : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  let i1 ← pick.N / 2#usize
  pick.add_cosines_loop { start := 0#usize, «end» := i1 } a i «by» sums

/-- [graupel::pick::embedded]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.embedded_loop.body
  (c : Array Std.I64 256#usize) («by» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize c i
    if i1 != 0#i64
    then
      let i2 ← Array.index_usize c i
      let sums1 ← pick.add_cosines i2 i «by» sums
      ok (cont (iter1, sums1))
    else ok (cont (iter1, sums))

/-- [graupel::pick::embedded]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.embedded_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  («by» : Std.Usize) (sums : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, sums1) => pick.embedded_loop.body c «by» iter1 sums1)
    (iter, sums)

/-- [graupel::pick::embedded]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.embedded
  (c : Array Std.I64 256#usize) («by» : Std.Usize) :
  Result (Array Std.I64 128#usize)
  := do
  let sums := Array.repeat 128#usize 0#i64
  pick.embedded_loop { start := 0#usize, «end» := pick.N } c «by» sums

/-- [graupel::pick::peak]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.peak_loop.body
  (real : Array Std.I64 128#usize) (imaginary : Array Std.I64 128#usize)
  (iter : core.ops.range.Range Std.Usize) (peak : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done peak)
  | some j =>
    let i ← Array.index_usize real j
    let i1 ← Array.index_usize real j
    let i2 ← i * i1
    let i3 ← Array.index_usize imaginary j
    let i4 ← Array.index_usize imaginary j
    let i5 ← i3 * i4
    let size ← i2 + i5
    if size > peak
    then ok (cont (iter1, size))
    else ok (cont (iter1, peak))

/-- [graupel::pick::peak]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.peak_loop
  (iter : core.ops.range.Range Std.Usize) (real : Array Std.I64 128#usize)
  (imaginary : Array Std.I64 128#usize) (peak : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, peak1) => pick.peak_loop.body real imaginary iter1 peak1)
    (iter, peak)

/-- [graupel::pick::peak]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.peak (c : Array Std.I64 256#usize) : Result Std.I64 := do
  let real ← pick.embedded c 0#usize
  let i ← 3#usize * pick.N
  let i1 ← i / 2#usize
  let imaginary ← pick.embedded c i1
  let i2 ← pick.N / 2#usize
  pick.peak_loop { start := 0#usize, «end» := i2 } real imaginary 0#i64

/-- [graupel::pick::add_products]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.add_products_loop.body
  (c : Array Std.I64 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some k =>
    let i ← j + k
    if i < pick.N
    then
      let i1 ← Array.index_usize c j
      let i2 ← j + k
      let i3 ← Array.index_usize c i2
      let i4 ← i1 * i3
      let i5 ← Array.index_usize e k
      let i6 ← i5 + i4
      let a ← Array.update e k i6
      ok (cont (iter1, a))
    else
      let i1 ← Array.index_usize c j
      let i2 ← j + k
      let i3 ← i2 - pick.N
      let i4 ← Array.index_usize c i3
      let i5 ← i1 * i4
      let i6 ← Array.index_usize e k
      let i7 ← i6 - i5
      let a ← Array.update e k i7
      ok (cont (iter1, a))

/-- [graupel::pick::add_products]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.add_products_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (j : Std.Usize) (e : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, e1) => pick.add_products_loop.body c j iter1 e1)
    (iter, e)

/-- [graupel::pick::add_products]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.add_products
  (c : Array Std.I64 256#usize) (j : Std.Usize) (e : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  let i ← pick.N / 2#usize
  pick.add_products_loop { start := 0#usize, «end» := i } c j e

/-- [graupel::pick::autocorrelation]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.autocorrelation_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (e : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some j =>
    let i ← Array.index_usize c j
    if i != 0#i64
    then let e1 ← pick.add_products c j e
         ok (cont (iter1, e1))
    else ok (cont (iter1, e))

/-- [graupel::pick::autocorrelation]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.autocorrelation_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (e : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, e1) => pick.autocorrelation_loop.body c iter1 e1)
    (iter, e)

/-- [graupel::pick::autocorrelation]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.autocorrelation
  (c : Array Std.I64 256#usize) : Result (Array Std.I64 128#usize) := do
  let e := Array.repeat 128#usize 0#i64
  let e1 ← pick.autocorrelation_loop { start := 0#usize, «end» := pick.N } c e
  Array.update e1 0#usize 1#i64

/-- [graupel::pick::PEAK]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.graupel.pick.PEAK : Std.I64 := 392#i64

/-- [graupel::pick::ENERGY]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.graupel.pick.ENERGY : Std.I64 := 1250#i64

/-- [graupel::pick::admissible]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.admissible (c : Array Std.I64 256#usize) : Result Bool := do
  let e ← pick.autocorrelation c
  let i ← pick.weight c
  if i = 49#usize
  then
    let i1 ← pick.energy e
    if i1 <= pick.ENERGY
    then
      let b ← pick.small e
      if b
      then let i2 ← pick.peak c
           let i3 ← pick.PEAK <<< 48#i32
           ok (i2 <= i3)
      else ok false
    else ok false
  else ok false

/-- [graupel::pick::start]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.start (e : Std.Usize) : Result Std.Usize := do
  if e < pick.N
  then pick.N - e
  else let i ← 3#usize * pick.N
       i - e

/-- [graupel::pick::{graupel::pick::Offsets}::added]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.Offsets.added_loop.body
  (self : pick.Offsets) (w : Slice Std.U16) (column : Std.Usize)
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let i ← Slice.index_usize w m
    let i1 ← pick.ROWS
    let i2 ← i1 * column
    let i3 ← m / pick.N
    let i4 ← i2 + i3
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) self.entries i4
    let i5 ← m % pick.N
    let i6 ← start + i5
    let i7 ← Array.index_usize a i6
    let i8 ← lift (core.num.U16.wrapping_add i i7)
    let sum1 ← alloc.vec.Vec.push sum i8
    ok (cont (iter1, sum1))

/-- [graupel::pick::{graupel::pick::Offsets}::added]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.Offsets.added_loop
  (iter : core.ops.range.Range Std.Usize) (self : pick.Offsets)
  (w : Slice Std.U16) (column : Std.Usize) (start : Std.Usize)
  (sum : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, sum1) => pick.Offsets.added_loop.body self w column start
      iter1 sum1)
    (iter, sum)

/-- [graupel::pick::{graupel::pick::Offsets}::added]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.Offsets.added
  (self : pick.Offsets) (w : Slice Std.U16) (column : Std.Usize)
  (e : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let start ← pick.start e
  let i ← fips.LEN_K
  let sum := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← fips.LEN_K
  pick.Offsets.added_loop { start := 0#usize, «end» := i1 } self w column start
    sum

/-- [graupel::pick::{graupel::pick::Offsets}::moved]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.Offsets.moved
  (self : pick.Offsets) (w : Slice Std.U16) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← k % 512#usize
  let v ← pick.Offsets.added self w 0#usize i
  let s := alloc.vec.Vec.deref v
  let i1 ← k / 512#usize
  pick.Offsets.added self s 1#usize i1

/-- [graupel::pick::try_offset]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.try_offset
  (offsets : pick.Offsets) (mu : Array Std.U8 64#usize) (w : Slice Std.U16)
  (offset : Std.Usize) :
  Result (Option pick.Pick)
  := do
  let v ← pick.Offsets.moved offsets w offset
  let s := alloc.vec.Vec.deref v
  let w1 ← pick.high_bits s
  let s1 := alloc.vec.Vec.deref w1
  let c_tilde ← fips.commitment_hash mu s1
  let c ← fips.challenge c_tilde
  let b ← pick.admissible c
  if b
  then ok (some { offset, w1, c_tilde, c })
  else ok none

/-- [graupel::pick::OFFSETS]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.OFFSETS : Result Std.Usize := 1#usize <<< 13#i32

/-- [graupel::pick::next_rank]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.next_rank_loop.body
  (scores : Slice Std.U32) (floor : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (least : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done least)
  | some k =>
    let i ← Slice.index_usize scores k
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← pick.OFFSETS
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i1 * i3
    let i5 ← lift (UScalar.cast .U64 k)
    let rank ← i4 + i5
    if floor <= rank
    then
      if rank < least
      then ok (cont (iter1, rank))
      else ok (cont (iter1, least))
    else ok (cont (iter1, least))

/-- [graupel::pick::next_rank]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.next_rank_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice Std.U32)
  (floor : Std.U64) (least : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, least1) => pick.next_rank_loop.body scores floor iter1 least1)
    (iter, least)

/-- [graupel::pick::next_rank]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.next_rank
  (scores : Slice Std.U32) (floor : Std.U64) : Result Std.U64 := do
  let i := Slice.len scores
  pick.next_rank_loop { start := 0#usize, «end» := i } scores floor
    core.num.U64.MAX

/-- [graupel::pick::FREE]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible]
def _root_.graupel.pick.FREE : Result Std.U16 := do let i ← pick.HALF
                                                    i - 122#u16

/-- [graupel::pick::cost]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.cost (p : Std.U16) : Result Std.U32 := do
  let i ← pick.HALF
  let i1 ← lift (core.num.U16.wrapping_add p i)
  let i2 ← pick.RANGE
  let i3 ← i2 - 1#u16
  let off ← lift (i1 &&& i3)
  let i4 ← pick.HALF
  let far ←
    if off < i4
    then do
         let i5 ← pick.HALF
         ok (core.num.U16.wrapping_sub i5 off)
    else do
         let i5 ← pick.HALF
         ok (core.num.U16.wrapping_sub off i5)
  let i5 ← pick.FREE
  let past ←
    if far < i5
    then ok 0#u16
    else do
         let i6 ← pick.FREE
         ok (core.num.U16.wrapping_sub far i6)
  let i6 ← lift (core.num.U16.wrapping_mul past past)
  ok (UScalar.cast .U32 i6)

/-- [graupel::pick::polynomial_score]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.polynomial_score_loop.body
  (base : Slice Std.U16) (turned : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some n =>
    let i ← Slice.index_usize base n
    let i1 ← Slice.index_usize turned n
    let i2 ← lift (core.num.U16.wrapping_add i i1)
    let i3 ← pick.cost i2
    let sum1 ← lift (core.num.U32.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [graupel::pick::polynomial_score]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.polynomial_score_loop
  (iter : core.ops.range.Range Std.Usize) (base : Slice Std.U16)
  (turned : Slice Std.U16) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => pick.polynomial_score_loop.body base turned iter1
      sum1)
    (iter, sum)

/-- [graupel::pick::polynomial_score]:
    Source: 'graupel/core/src/pick.rs' -/
@[reducible]
def _root_.graupel.pick.polynomial_score
  (base : Slice Std.U16) (turned : Slice Std.U16) : Result Std.U32 := do
  pick.polynomial_score_loop { start := 0#usize, «end» := pick.N } base turned
    0#u32

/-- [graupel::pick::{graupel::pick::Offsets}::score]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.Offsets.score_loop.body
  (self : pick.Offsets) (base : Slice Std.U16) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← pick.N * i
    let i2 ← pick.N * i
    let i3 ← i2 + pick.N
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) base { start := i1, «end» := i3 }
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) self.entries i
    let i4 ← start + pick.N
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)) a
        { start, «end» := i4 }
    let i5 ← pick.polynomial_score s s1
    let sum1 ← sum + i5
    ok (cont (iter1, sum1))

/-- [graupel::pick::{graupel::pick::Offsets}::score]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.Offsets.score_loop
  (iter : core.ops.range.Range Std.Usize) (self : pick.Offsets)
  (base : Slice Std.U16) (start : Std.Usize) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => pick.Offsets.score_loop.body self base start iter1
      sum1)
    (iter, sum)

/-- [graupel::pick::{graupel::pick::Offsets}::score]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.Offsets.score
  (self : pick.Offsets) (base : Slice Std.U16) (e : Std.Usize) :
  Result Std.U32
  := do
  let start ← pick.start e
  let i ← pick.ROWS
  pick.Offsets.score_loop { start := 0#usize, «end» := i } self base start
    0#u32

/-- [graupel::pick::{graupel::pick::Offsets}::add_scores]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.Offsets.add_scores_loop.body
  (self : pick.Offsets) (base : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (scores : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scores)
  | some first =>
    let s := alloc.vec.Vec.deref base
    let i ← pick.Offsets.score self s first
    let scores1 ← alloc.vec.Vec.push scores i
    ok (cont (iter1, scores1))

/-- [graupel::pick::{graupel::pick::Offsets}::add_scores]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.Offsets.add_scores_loop
  (iter : core.ops.range.Range Std.Usize) (self : pick.Offsets)
  (scores : alloc.vec.Vec Std.U32) (base : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, scores1) => pick.Offsets.add_scores_loop.body self base iter1
      scores1)
    (iter, scores)

/-- [graupel::pick::{graupel::pick::Offsets}::add_scores]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.Offsets.add_scores
  (self : pick.Offsets) (w : Slice Std.U16) (second : Std.Usize)
  (scores : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let base ← pick.Offsets.added self w 1#usize second
  pick.Offsets.add_scores_loop { start := 0#usize, «end» := 512#usize } self
    scores base

/-- [graupel::pick::{graupel::pick::Offsets}::scores]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.Offsets.scores_loop.body
  (self : pick.Offsets) (w : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (scores : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scores)
  | some second =>
    let scores1 ← pick.Offsets.add_scores self w second scores
    ok (cont (iter1, scores1))

/-- [graupel::pick::{graupel::pick::Offsets}::scores]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.Offsets.scores_loop
  (iter : core.ops.range.Range Std.Usize) (self : pick.Offsets)
  (w : Slice Std.U16) (scores : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, scores1) => pick.Offsets.scores_loop.body self w iter1
      scores1)
    (iter, scores)

/-- [graupel::pick::{graupel::pick::Offsets}::scores]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.Offsets.scores
  (self : pick.Offsets) (w : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← pick.OFFSETS
  let scores := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← pick.OFFSETS
  let i2 ← i1 / 512#usize
  pick.Offsets.scores_loop { start := 0#usize, «end» := i2 } self w scores

/-- [graupel::pick::TRIED]
    Source: 'graupel/core/src/pick.rs' -/
@[global_simps, irreducible] def _root_.graupel.pick.TRIED : Std.Usize := 16#usize

/-- [graupel::pick::pick]: loop body 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop_body]
def _root_.graupel.pick.pick_loop.body
  (offsets : pick.Offsets) (mu : Array Std.U8 64#usize) (w : Slice Std.U16)
  (scores : alloc.vec.Vec Std.U32) (floor : Std.U64) (tried : Std.Usize)
  (picked : Option pick.Pick) :
  Result (ControlFlow (Std.U64 × Std.Usize × (Option pick.Pick)) (Option
    pick.Pick))
  := do
  if tried < pick.TRIED
  then
    let b := core.option.Option.is_none picked
    if b
    then
      let s := alloc.vec.Vec.deref scores
      let rank ← pick.next_rank s floor
      let i ← pick.OFFSETS
      let i1 ← lift (UScalar.cast .U64 i)
      let i2 ← rank % i1
      let i3 ← lift (UScalar.cast .Usize i2)
      let picked1 ← pick.try_offset offsets mu w i3
      let floor1 ← rank + 1#u64
      let tried1 ← tried + 1#usize
      ok (cont (floor1, tried1, picked1))
    else ok (done picked)
  else ok (done picked)

/-- [graupel::pick::pick]: loop 0:
    Source: 'graupel/core/src/pick.rs' -/
@[rust_loop]
def _root_.graupel.pick.pick_loop
  (offsets : pick.Offsets) (mu : Array Std.U8 64#usize) (w : Slice Std.U16)
  (scores : alloc.vec.Vec Std.U32) (floor : Std.U64) (tried : Std.Usize)
  (picked : Option pick.Pick) :
  Result (Option pick.Pick)
  := do
  loop
    (fun (floor1, tried1, picked1) => pick.pick_loop.body offsets mu w scores
      floor1 tried1 picked1)
    (floor, tried, picked)

/-- [graupel::pick::pick]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.pick
  (offsets : pick.Offsets) (mu : Array Std.U8 64#usize) (w : Slice Std.U16) :
  Result (Option pick.Pick)
  := do
  let scores ← pick.Offsets.scores offsets w
  pick.pick_loop offsets mu w scores 0#u64 0#usize none

/-- [graupel::pick::{graupel::pick::Pick}::shift]:
    Source: 'graupel/core/src/pick.rs' -/
def _root_.graupel.pick.Pick.shift (self : pick.Pick) : Result (alloc.vec.Vec Std.I64) := do
  let i ← fips.LEN_L
  let y ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let i1 ← self.offset % 512#usize
  let i2 ← if i1 < pick.N
           then ok 1#i64
           else ok (-1)#i64
  let i3 ← self.offset % pick.N
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) y
      i3
  let y1 := index_mut_back i2
  let i4 ← self.offset / 512#usize
  let i5 ← pick.N + i4
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) y1
      i5
  ok (index_mut_back1 1#i64)

end graupel
