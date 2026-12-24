-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRings.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::prime::TWIST]
    Source: 'seed-engine/src/prime.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.prime.TWIST : Std.U64 := 7#u64

/-- [seed_engine::prime::mul]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.mul (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let i2 ← lift (core.num.U128.wrapping_mul i i1)
  prime.reduce i2

/-- [seed_engine::prime::power]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.power_loop.body
  (e : Std.U64) (iter : core.ops.range.Range Std.I32) (out : Std.U64)
  (square : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64 × Std.U64)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← e >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let out1 ← if i2 = 1#u64
               then prime.mul out square
               else ok out
    let square1 ← prime.mul square square
    ok (cont (iter1, out1, square1))

/-- [seed_engine::prime::power]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.power_loop
  (iter : core.ops.range.Range Std.I32) (e : Std.U64) (out : Std.U64)
  (square : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1, square1) => prime.power_loop.body e iter1 out1 square1)
    (iter, out, square)

/-- [seed_engine::prime::power]:
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.power (a : Std.U64) (e : Std.U64) : Result Std.U64 := do
  prime.power_loop { start := 0#i32, «end» := 49#i32 } e 1#u64 a

/-- [seed_engine::prime::inverse]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.inverse (a : Std.U64) : Result Std.U64 := do
  let i ← prime.P
  let i1 ← i - 2#u64
  prime.power a i1

/-- [seed_engine::prime::star]: loop body 2:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.star_loop0_loop0_loop0.body
  (i : Std.Usize) (x : Slice Std.U64) (s : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i1 ← b + i
    let i2 ← Slice.index_usize x i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← Slice.index_usize s b
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← lift (core.num.U128.wrapping_mul i3 i5)
    let sum1 ← lift (core.num.U128.wrapping_add sum i6)
    ok (cont (iter1, sum1))

/-- [seed_engine::prime::star]: loop 2:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.star_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (sum : Std.U128)
  (x : Slice Std.U64) (s : Slice Std.U64) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => prime.star_loop0_loop0_loop0.body i x s iter1 sum1)
    (iter, sum)

/-- [seed_engine::prime::star]: loop body 3:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.star_loop0_loop0_loop1.body
  (i : Std.Usize) (x : Slice Std.U64) (s : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i1 ← b + i
    let i2 ← i1 - 256#usize
    let i3 ← Slice.index_usize x i2
    let i4 ← prime.P
    let i5 ← lift (core.num.U64.wrapping_sub i4 i3)
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← Slice.index_usize s b
    let i8 ← lift (UScalar.cast .U128 i7)
    let i9 ← lift (core.num.U128.wrapping_mul i6 i8)
    let sum1 ← lift (core.num.U128.wrapping_add sum i9)
    ok (cont (iter1, sum1))

/-- [seed_engine::prime::star]: loop 3:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.star_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (sum : Std.U128)
  (x : Slice Std.U64) (s : Slice Std.U64) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => prime.star_loop0_loop0_loop1.body i x s iter1 sum1)
    (iter, sum)

/-- [seed_engine::prime::star]: loop body 1:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.star_loop0_loop0.body
  (x : Slice Std.U64) (s : Slice Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i1 ← 256#usize * l
    let i2 ← l + 1#usize
    let i3 ← 256#usize * i2
    let x1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i1, «end» := i3 }
    let i4 ← 256#usize * l
    let i5 ← l + 1#usize
    let i6 ← 256#usize * i5
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s { start := i4, «end» := i6 }
    let i7 ← 256#usize - i
    let sum1 ←
      prime.star_loop0_loop0_loop0 { start := 0#usize, «end» := i7 } i sum x1
        s1
    let i8 ← 256#usize - i
    let sum2 ←
      prime.star_loop0_loop0_loop1 { start := i8, «end» := 256#usize } i sum1
        x1 s1
    ok (cont (iter1, sum2))

/-- [seed_engine::prime::star]: loop 1:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.star_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (s : Slice Std.U64) (i : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => prime.star_loop0_loop0.body x s i iter1 sum1)
    (iter, sum)

/-- [seed_engine::prime::star]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.star_loop0.body
  (x : Slice Std.U64) (s : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len s
    let i2 ← i1 / 256#usize
    let sum ←
      prime.star_loop0_loop0 { start := 0#usize, «end» := i2 } x s i 0#u128
    let i3 ← prime.reduce sum
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::prime::star]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.star_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (s : Slice Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => prime.star_loop0.body x s iter1 out1)
    (iter, out)

/-- [seed_engine::prime::star]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.star
  (x : Slice Std.U64) (s : Slice Std.U64) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  prime.star_loop0 { start := 0#usize, «end» := count } x s out

/-- [seed_engine::prime::up]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.up (r : Std.U64) : Result Std.U64 := do
  let i ← prime.P
  let i1 ← i >>> 17#i32
  let i2 ← lift (core.num.U64.wrapping_mul i1 r)
  let i3 ← r >>> 16#i32
  ok (core.num.U64.wrapping_add i2 i3)

/-- [seed_engine::prime::down]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.down (r : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 r)
  let i1 ← prime.OVER
  let i2 ← lift (core.num.U128.wrapping_mul i i1)
  let i3 ← i2 >>> 71#i32
  let guess ← lift (UScalar.cast .U64 i3)
  let i4 ← r <<< 41#i32
  let i5 ← prime.P
  let i6 ← lift (core.num.U64.wrapping_mul guess i5)
  let rest ← lift (core.num.U64.wrapping_sub i4 i6)
  let i7 ← prime.P
  let i8 ← lift (core.num.U64.wrapping_sub rest i7)
  let i9 ← i8 >>> 63#i32
  let i10 ← lift (1#u64 ^^^ i9)
  ok (core.num.U64.wrapping_add guess i10)

/-- [seed_engine::prime::phi]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.phi_loop.body
  (set : Std.U32) (j : Std.Usize) (iter : core.ops.range.Range Std.U64)
  («over» : Std.U64) (under : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done («over», under))
  | some u =>
    let i ← set >>> u
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← u + 1#u64
      let i3 ← lift (UScalar.cast .U64 j)
      let i4 ← i3 + 1#u64
      let i5 ← prime.sub i2 i4
      let over1 ← prime.mul «over» i5
      let i6 ← u + 1#u64
      let under1 ← prime.mul under i6
      ok (cont (iter1, over1, under1))
    else ok (cont (iter1, «over», under))

/-- [seed_engine::prime::phi]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.phi_loop
  (iter : core.ops.range.Range Std.U64) (set : Std.U32) (j : Std.Usize)
  («over» : Std.U64) (under : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, over1, under1) => prime.phi_loop.body set j iter1 over1
      under1)
    (iter, «over», under)

/-- [seed_engine::prime::phi]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.phi (set : Std.U32) (j : Std.Usize) : Result Std.U64 := do
  let («over», under) ←
    prime.phi_loop { start := 0#u64, «end» := 32#u64 } set j 1#u64 1#u64
  let i ← prime.inverse under
  prime.mul «over» i

/-- [seed_engine::prime::lagrange]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.lagrange (panel : Std.U32) (j : Std.Usize) : Result Std.U64 := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let i3 ← prime.phi i2 j
  prime.inverse i3

/-- [seed_engine::prime::draw]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.draw_loop.body
  (s : mldsa.keccak.Stream) (bytes : Array Std.U8 8#usize) (good : Bool) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U8 8#usize) × Bool)
    (mldsa.keccak.Stream × (Array Std.U8 8#usize)))
  := do
  if good
  then ok (done (s, bytes))
  else
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let bytes1 := to_slice_mut_back s3
    let i ← lift (core.num.U64.from_le_bytes bytes1)
    let good1 ← prime.fits i
    ok (cont (s2, bytes1, good1))

/-- [seed_engine::prime::draw]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.draw_loop
  (s : mldsa.keccak.Stream) (bytes : Array Std.U8 8#usize) (good : Bool) :
  Result (mldsa.keccak.Stream × (Array Std.U8 8#usize))
  := do
  loop
    (fun (s1, bytes1, good1) => prime.draw_loop.body s1 bytes1 good1)
    (s, bytes, good)

/-- [seed_engine::prime::draw]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.draw
  (s : mldsa.keccak.Stream) : Result (Std.U64 × mldsa.keccak.Stream) := do
  let bytes := Array.repeat 8#usize 0#u8
  let (s1, bytes1) ← prime.draw_loop s bytes false
  let i ← lift (core.num.U64.from_le_bytes bytes1)
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← prime.reduce i1
  ok (i2, s1)

/-- [seed_engine::prime::{impl core::clone::Clone for seed_engine::prime::Six}::clone]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.Insts.CoreCloneClone.clone
  (self : prime.Six) : Result prime.Six := do
  ok self

/-- Trait implementation: [seed_engine::prime::{impl core::clone::Clone for seed_engine::prime::Six}]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.CoreCloneClone : core.clone.Clone prime.Six := {
  clone := prime.Six.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::prime::{impl core::marker::Copy for seed_engine::prime::Six}]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.CoreMarkerCopy : core.marker.Copy prime.Six := {
  cloneInst := prime.Six.Insts.CoreCloneClone
}

/-- [seed_engine::prime::{impl core::default::Default for seed_engine::prime::Six}::default]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.Insts.CoreDefaultDefault.default : Result prime.Six := do
  let a ← core.default.DefaultArray.default 6#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [seed_engine::prime::{impl core::default::Default for seed_engine::prime::Six}]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.CoreDefaultDefault : core.default.Default prime.Six := {
  default := prime.Six.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::prime::{impl core::marker::StructuralPartialEq for seed_engine::prime::Six}]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq prime.Six := {
}

/-- [seed_engine::prime::{impl core::cmp::PartialEq<seed_engine::prime::Six> for seed_engine::prime::Six}::eq]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.Insts.CoreCmpPartialEqSix.eq
  (self : prime.Six) (other : prime.Six) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- Trait implementation: [seed_engine::prime::{impl core::cmp::PartialEq<seed_engine::prime::Six> for seed_engine::prime::Six}]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.CoreCmpPartialEqSix : core.cmp.PartialEq prime.Six
  prime.Six := {
  eq := prime.Six.Insts.CoreCmpPartialEqSix.eq
}

/-- [seed_engine::prime::{impl core::cmp::Eq for seed_engine::prime::Six}::assert_fields_are_eq]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.Insts.CoreCmpEq.assert_fields_are_eq
  (self : prime.Six) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::prime::{impl core::cmp::Eq for seed_engine::prime::Six}]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.CoreCmpEq : core.cmp.Eq prime.Six := {
  partialEqInst := prime.Six.Insts.CoreCmpPartialEqSix
  assert_fields_are_eq := prime.Six.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [seed_engine::prime::{impl zeroize::DefaultIsZeroes for seed_engine::prime::Six}]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes prime.Six
  := {
  coremarkerCopyInst := prime.Six.Insts.CoreMarkerCopy
  coredefaultDefaultInst := prime.Six.Insts.CoreDefaultDefault
}

/-- [seed_engine::prime::{seed_engine::prime::Six}::BYTES]
    Source: 'seed-engine/src/prime.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.prime.Six.BYTES : Std.Usize := 37#usize

/-- [seed_engine::prime::{seed_engine::prime::Six}::of]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.of (v : Slice Std.U64) : Result prime.Six := do
  let i ← Slice.index_usize v 0#usize
  let i1 ← Slice.index_usize v 1#usize
  let i2 ← Slice.index_usize v 2#usize
  let i3 ← Slice.index_usize v 3#usize
  let i4 ← Slice.index_usize v 4#usize
  let i5 ← Slice.index_usize v 5#usize
  ok (Array.make 6#usize [ i, i1, i2, i3, i4, i5 ])

/-- [seed_engine::prime::{seed_engine::prime::Six}::plus]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (b : prime.Six)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six × (Array
    Std.U64 6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← Array.index_usize b i
    let i3 ← prime.add i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, b, a))

/-- [seed_engine::prime::{seed_engine::prime::Six}::plus]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.plus_loop
  (iter : core.ops.range.Range Std.Usize) (b : prime.Six)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, b1, out1) => prime.Six.plus_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [seed_engine::prime::{seed_engine::prime::Six}::plus]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.plus (self : prime.Six) (b : prime.Six) : Result prime.Six := do
  let out ← prime.Six.plus_loop { start := 0#usize, «end» := 6#usize } b self
  ok out

/-- [seed_engine::prime::{seed_engine::prime::Six}::minus]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.minus_loop.body
  (iter : core.ops.range.Range Std.Usize) (b : prime.Six)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six × (Array
    Std.U64 6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← Array.index_usize b i
    let i3 ← prime.sub i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, b, a))

/-- [seed_engine::prime::{seed_engine::prime::Six}::minus]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.minus_loop
  (iter : core.ops.range.Range Std.Usize) (b : prime.Six)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, b1, out1) => prime.Six.minus_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [seed_engine::prime::{seed_engine::prime::Six}::minus]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.minus (self : prime.Six) (b : prime.Six) : Result prime.Six := do
  let out ← prime.Six.minus_loop { start := 0#usize, «end» := 6#usize } b self
  ok out

/-- [seed_engine::prime::{seed_engine::prime::Six}::scale]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.scale_loop.body
  (a : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← prime.mul i1 a
    let a1 ← Array.update out i i2
    ok (cont (iter1, a1))

/-- [seed_engine::prime::{seed_engine::prime::Six}::scale]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.scale_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U64)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, out1) => prime.Six.scale_loop.body a iter1 out1)
    (iter, out)

/-- [seed_engine::prime::{seed_engine::prime::Six}::scale]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.scale (self : prime.Six) (a : Std.U64) : Result prime.Six := do
  let out ← prime.Six.scale_loop { start := 0#usize, «end» := 6#usize } a self
  ok out

/-- [seed_engine::prime::{seed_engine::prime::Six}::times]: loop body 1:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.times_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : prime.Six)
  (b : prime.Six) (wide : Array Std.U128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six × prime.Six
    × (Array Std.U128 12#usize)) (prime.Six × prime.Six × (Array Std.U128
    12#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, b, wide))
  | some j =>
    let i1 ← i + j
    let i2 ← Array.index_usize wide i1
    let i3 ← Array.index_usize self i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← Array.index_usize b j
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← lift (core.num.U128.wrapping_mul i4 i6)
    let i8 ← lift (core.num.U128.wrapping_add i2 i7)
    let i9 ← i + j
    let a ← Array.update wide i9 i8
    ok (cont (iter1, self, b, a))

/-- [seed_engine::prime::{seed_engine::prime::Six}::times]: loop 1:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : prime.Six) (b : prime.Six)
  (wide : Array Std.U128 12#usize) (i : Std.Usize) :
  Result (prime.Six × prime.Six × (Array Std.U128 12#usize))
  := do
  loop
    (fun (iter1, self1, b1, wide1) => prime.Six.times_loop0_loop0.body i iter1
      self1 b1 wide1)
    (iter, self, b, wide)

/-- [seed_engine::prime::{seed_engine::prime::Six}::times]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.times_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : prime.Six) (b : prime.Six)
  (wide : Array Std.U128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six × prime.Six
    × (Array Std.U128 12#usize)) (Array Std.U128 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let (self1, b1, wide1) ←
      prime.Six.times_loop0_loop0 { start := 0#usize, «end» := 6#usize } self b
        wide i
    ok (cont (iter1, self1, b1, wide1))

/-- [seed_engine::prime::{seed_engine::prime::Six}::times]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.times_loop0
  (iter : core.ops.range.Range Std.Usize) (self : prime.Six) (b : prime.Six)
  (wide : Array Std.U128 12#usize) :
  Result (Array Std.U128 12#usize)
  := do
  loop
    (fun (iter1, self1, b1, wide1) => prime.Six.times_loop0.body iter1 self1 b1
      wide1)
    (iter, self, b, wide)

/-- [seed_engine::prime::{seed_engine::prime::Six}::times]: loop body 2:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.times_loop1.body
  (wide : Array Std.U128 12#usize) (iter : core.ops.range.Range Std.Usize)
  (out : prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six) prime.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize wide i
    let i2 ← 6#usize + i
    let i3 ← Array.index_usize wide i2
    let i4 ← lift (UScalar.cast .U128 prime.TWIST)
    let i5 ← lift (core.num.U128.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U128.wrapping_add i1 i5)
    let i7 ← prime.reduce i6
    let a ← Array.update out i i7
    ok (cont (iter1, a))

/-- [seed_engine::prime::{seed_engine::prime::Six}::times]: loop 2:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.times_loop1
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U128 12#usize)
  (out : prime.Six) :
  Result prime.Six
  := do
  loop
    (fun (iter1, out1) => prime.Six.times_loop1.body wide iter1 out1)
    (iter, out)

/-- [seed_engine::prime::{seed_engine::prime::Six}::times]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.times (self : prime.Six) (b : prime.Six) : Result prime.Six := do
  let wide := Array.repeat 12#usize 0#u128
  let wide1 ←
    prime.Six.times_loop0 { start := 0#usize, «end» := 6#usize } self b wide
  let out ← prime.Six.Insts.CoreDefaultDefault.default
  prime.Six.times_loop1 { start := 0#usize, «end» := 6#usize } wide1 out

/-- [seed_engine::prime::{seed_engine::prime::Six}::draw]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.draw
  (s : mldsa.keccak.Stream) : Result (prime.Six × mldsa.keccak.Stream) := do
  let (i, s1) ← prime.draw s
  let (i1, s2) ← prime.draw s1
  let (i2, s3) ← prime.draw s2
  let (i3, s4) ← prime.draw s3
  let (i4, s5) ← prime.draw s4
  let (i5, s6) ← prime.draw s5
  ok (Array.make 6#usize [ i, i1, i2, i3, i4, i5 ], s6)

/-- [seed_engine::prime::{seed_engine::prime::Six}::encode]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.encode
  (self : prime.Six) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self)
  wire.put_wide out s 49#usize

/-- [seed_engine::prime::take]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.take_loop.body
  (out : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← prime.P
    ok (cont (iter1, good && (i1 < i2)))

/-- [seed_engine::prime::take]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.take_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => prime.take_loop.body out iter1 good1)
    (iter, good)

/-- [seed_engine::prime::take]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.take
  (b : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let r ← wire.take_wide b count 49#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let good ← prime.take_loop { start := 0#usize, «end» := count } val true
    if good
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual

/-- [seed_engine::prime::{seed_engine::prime::Six}::decode]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.Six.decode
  (b : Slice Std.U8) : Result (core.result.Result prime.Six Abort) := do
  let r ← prime.take b 6#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let s1 ← prime.Six.of s
    ok (core.result.Result.Ok s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      prime.Six (core.convert.FromSame Abort) residual

/-- [seed_engine::prime::put_ring]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.put_ring_loop.body
  (values : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 6#usize * i
    let i2 ← i + 1#usize
    let i3 ← 6#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) values { start := i1, «end» := i3 }
    let out1 ← wire.put_wide out s 49#usize
    ok (cont (iter1, out1))

/-- [seed_engine::prime::put_ring]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.put_ring_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prime.put_ring_loop.body values iter1 out1)
    (iter, out)

/-- [seed_engine::prime::put_ring]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.put_ring
  (out : alloc.vec.Vec Std.U8) (values : Slice Std.U64) (whole : Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if whole
  then
    let i := Slice.len values
    let i1 ← i / 6#usize
    prime.put_ring_loop { start := 0#usize, «end» := i1 } out values
  else wire.put_wide out values 49#usize

/-- [seed_engine::prime::take_ring]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.take_ring_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (core.result.Result (alloc.vec.Vec Std.U64) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let i1 ← prime.Six.BYTES * i
    let i2 ← i + 1#usize
    let i3 ← prime.Six.BYTES * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let r ← prime.take s 6#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [seed_engine::prime::take_ring]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.take_ring_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  loop
    (fun (iter1, out1) => prime.take_ring_loop.body b iter1 out1)
    (iter, out)

/-- [seed_engine::prime::take_ring]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.take_ring
  (b : Slice Std.U8) (whole : Bool) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  if whole
  then
    let i := Slice.len b
    let i1 ← prime.Six.BYTES * count
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← 6#usize * count
      let out := alloc.vec.Vec.with_capacity Std.U64 i2
      prime.take_ring_loop { start := 0#usize, «end» := count } b out
  else prime.take b count

/-- [seed_engine::prime::elements]: loop body 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.elements_loop.body
  (all : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six)) (alloc.vec.Vec prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 6#usize * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) all
        { start := i1 }
    let s1 ← prime.Six.of s
    let out1 ← alloc.vec.Vec.push out s1
    ok (cont (iter1, out1))

/-- [seed_engine::prime::elements]: loop 0:
    Source: 'seed-engine/src/prime.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.elements_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U64)
  (out : alloc.vec.Vec prime.Six) :
  Result (alloc.vec.Vec prime.Six)
  := do
  loop
    (fun (iter1, out1) => prime.elements_loop.body all iter1 out1)
    (iter, out)

/-- [seed_engine::prime::elements]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.elements
  (all : Slice Std.U64) : Result (alloc.vec.Vec prime.Six) := do
  let i := Slice.len all
  let i1 ← i / 6#usize
  let out := alloc.vec.Vec.with_capacity prime.Six i1
  let i2 := Slice.len all
  let i3 ← i2 / 6#usize
  prime.elements_loop { start := 0#usize, «end» := i3 } all out

end seed_engine
