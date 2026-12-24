-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::large::P]
    Source: 'seed-engine/src/large.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.large.P : Result Std.U64 := do let i ← 60392640#u64 * 8380417#u64
                                                      i + 1#u64

/-- [seed_engine::large::OVER]
    Source: 'seed-engine/src/large.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.large.OVER : Result Std.U128 := do
  let i ← 1#u128 <<< 112#i32
  let i1 ← large.P
  let i2 ← lift (UScalar.cast .U128 i1)
  i / i2

/-- [seed_engine::large::ROOM]
    Source: 'seed-engine/src/large.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.large.ROOM : Result Std.U64 := do
  let i ← large.P
  let i1 ← core.num.U64.MAX / i
  let i2 ← large.P
  i1 * i2

/-- [seed_engine::large::TWIST]
    Source: 'seed-engine/src/large.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.large.TWIST : Std.U64 := 31#u64

/-- [seed_engine::large::once]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.once (x : Std.U64) : Result Std.U64 := do
  let i ← large.P
  let y ← lift (core.num.U64.wrapping_sub x i)
  let i1 ← y >>> 63#i32
  let i2 ← core.num.U64.wrapping_neg i1
  let i3 ← large.P
  let i4 ← lift (i3 &&& i2)
  ok (core.num.U64.wrapping_add y i4)

/-- [seed_engine::large::reduce]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.reduce (x : Std.U128) : Result Std.U64 := do
  let i ← x >>> 47#i32
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← large.OVER
  let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
  let i5 ← i4 >>> 65#i32
  let guess ← lift (UScalar.cast .U64 i5)
  let i6 ← lift (UScalar.cast .U64 x)
  let i7 ← large.P
  let i8 ← lift (core.num.U64.wrapping_mul guess i7)
  let i9 ← lift (core.num.U64.wrapping_sub i6 i8)
  let i10 ← large.once i9
  large.once i10

/-- [seed_engine::large::add]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.add (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_add a b)
  large.once i

/-- [seed_engine::large::sub]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.sub (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← large.P
  let i1 ← lift (core.num.U64.wrapping_add a i)
  let i2 ← lift (core.num.U64.wrapping_sub i1 b)
  large.once i2

/-- [seed_engine::large::mul]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.mul (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let i2 ← lift (core.num.U128.wrapping_mul i i1)
  large.reduce i2

/-- [seed_engine::large::power]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.power_loop.body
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
               then large.mul out square
               else ok out
    let square1 ← large.mul square square
    ok (cont (iter1, out1, square1))

/-- [seed_engine::large::power]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.power_loop
  (iter : core.ops.range.Range Std.I32) (e : Std.U64) (out : Std.U64)
  (square : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1, square1) => large.power_loop.body e iter1 out1 square1)
    (iter, out, square)

/-- [seed_engine::large::power]:
    Source: 'seed-engine/src/large.rs' -/
@[reducible]
def _root_.seed_engine.large.power (a : Std.U64) (e : Std.U64) : Result Std.U64 := do
  large.power_loop { start := 0#i32, «end» := 49#i32 } e 1#u64 a

/-- [seed_engine::large::inverse]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.inverse (a : Std.U64) : Result Std.U64 := do
  let i ← large.P
  let i1 ← i - 2#u64
  large.power a i1

/-- [seed_engine::large::reduce_long]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.reduce_long (x : Std.U128) : Result Std.U64 := do
  let i ← x >>> 60#i32
  let i1 ← large.reduce i
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i2 <<< 60#i32
  let i4 ← 1#u128 <<< 60#i32
  let i5 ← i4 - 1#u128
  let i6 ← lift (x &&& i5)
  let i7 ← lift (i3 ||| i6)
  large.reduce i7

/-- [seed_engine::large::phi]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.phi_loop.body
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
      let i5 ← large.sub i2 i4
      let over1 ← large.mul «over» i5
      let i6 ← u + 1#u64
      let under1 ← large.mul under i6
      ok (cont (iter1, over1, under1))
    else ok (cont (iter1, «over», under))

/-- [seed_engine::large::phi]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.phi_loop
  (iter : core.ops.range.Range Std.U64) (set : Std.U32) (j : Std.Usize)
  («over» : Std.U64) (under : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, over1, under1) => large.phi_loop.body set j iter1 over1
      under1)
    (iter, «over», under)

/-- [seed_engine::large::phi]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.phi (set : Std.U32) (j : Std.Usize) : Result Std.U64 := do
  let («over», under) ←
    large.phi_loop { start := 0#u64, «end» := 32#u64 } set j 1#u64 1#u64
  let i ← large.inverse under
  large.mul «over» i

/-- [seed_engine::large::lagrange]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.lagrange (panel : Std.U32) (j : Std.Usize) : Result Std.U64 := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let i3 ← large.phi i2 j
  large.inverse i3

/-- [seed_engine::large::draw]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.draw_loop.body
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
    let i1 ← large.ROOM
    let good1 ← ct.open core.core.marker.CopyBool (i < i1)
    ok (cont (s2, bytes1, good1))

/-- [seed_engine::large::draw]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.draw_loop
  (s : mldsa.keccak.Stream) (bytes : Array Std.U8 8#usize) (good : Bool) :
  Result (mldsa.keccak.Stream × (Array Std.U8 8#usize))
  := do
  loop
    (fun (s1, bytes1, good1) => large.draw_loop.body s1 bytes1 good1)
    (s, bytes, good)

/-- [seed_engine::large::draw]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.draw
  (s : mldsa.keccak.Stream) : Result (Std.U64 × mldsa.keccak.Stream) := do
  let bytes := Array.repeat 8#usize 0#u8
  let (s1, bytes1) ← large.draw_loop s bytes false
  let i ← lift (core.num.U64.from_le_bytes bytes1)
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← large.reduce i1
  ok (i2, s1)

/-- [seed_engine::large::{impl core::clone::Clone for seed_engine::large::Six}::clone]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.Insts.CoreCloneClone.clone
  (self : large.Six) : Result large.Six := do
  ok self

/-- Trait implementation: [seed_engine::large::{impl core::clone::Clone for seed_engine::large::Six}]
    Source: 'seed-engine/src/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six.Insts.CoreCloneClone : core.clone.Clone large.Six := {
  clone := large.Six.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::large::{impl core::marker::Copy for seed_engine::large::Six}]
    Source: 'seed-engine/src/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six.Insts.CoreMarkerCopy : core.marker.Copy large.Six := {
  cloneInst := large.Six.Insts.CoreCloneClone
}

/-- [seed_engine::large::{impl core::default::Default for seed_engine::large::Six}::default]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.Insts.CoreDefaultDefault.default : Result large.Six := do
  let a ← core.default.DefaultArray.default 6#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [seed_engine::large::{impl core::default::Default for seed_engine::large::Six}]
    Source: 'seed-engine/src/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six.Insts.CoreDefaultDefault : core.default.Default large.Six := {
  default := large.Six.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::large::{impl zeroize::DefaultIsZeroes for seed_engine::large::Six}]
    Source: 'seed-engine/src/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes large.Six
  := {
  coremarkerCopyInst := large.Six.Insts.CoreMarkerCopy
  coredefaultDefaultInst := large.Six.Insts.CoreDefaultDefault
}

/-- [seed_engine::large::{seed_engine::large::Six}::BYTES]
    Source: 'seed-engine/src/large.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.large.Six.BYTES : Std.Usize := 37#usize

/-- [seed_engine::large::{seed_engine::large::Six}::of]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.of (v : Slice Std.U64) : Result large.Six := do
  let i ← Slice.index_usize v 0#usize
  let i1 ← Slice.index_usize v 1#usize
  let i2 ← Slice.index_usize v 2#usize
  let i3 ← Slice.index_usize v 3#usize
  let i4 ← Slice.index_usize v 4#usize
  let i5 ← Slice.index_usize v 5#usize
  ok (Array.make 6#usize [ i, i1, i2, i3, i4, i5 ])

/-- [seed_engine::large::{seed_engine::large::Six}::embed]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.embed (a : Std.U64) : Result large.Six := do
  ok (Array.make 6#usize [ a, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64 ])

/-- [seed_engine::large::{seed_engine::large::Six}::plus]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (b : large.Six)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six × large.Six
    × (Array Std.U64 6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let i3 ← large.add i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a))

/-- [seed_engine::large::{seed_engine::large::Six}::plus]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.plus_loop
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (b : large.Six)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1) => large.Six.plus_loop.body iter1 self1 b1
      out1)
    (iter, self, b, out)

/-- [seed_engine::large::{seed_engine::large::Six}::plus]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.plus (self : large.Six) (b : large.Six) : Result large.Six := do
  let out := Array.repeat 6#usize 0#u64
  let out1 ←
    large.Six.plus_loop { start := 0#usize, «end» := 6#usize } self b out
  ok out1

/-- [seed_engine::large::{seed_engine::large::Six}::minus]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.minus_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (b : large.Six)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six × large.Six
    × (Array Std.U64 6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let i3 ← large.sub i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a))

/-- [seed_engine::large::{seed_engine::large::Six}::minus]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.minus_loop
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (b : large.Six)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1) => large.Six.minus_loop.body iter1 self1 b1
      out1)
    (iter, self, b, out)

/-- [seed_engine::large::{seed_engine::large::Six}::minus]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.minus (self : large.Six) (b : large.Six) : Result large.Six := do
  let out := Array.repeat 6#usize 0#u64
  let out1 ←
    large.Six.minus_loop { start := 0#usize, «end» := 6#usize } self b out
  ok out1

/-- [seed_engine::large::{seed_engine::large::Six}::scale]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.scale_loop.body
  (a : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : large.Six)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six × (Array
    Std.U64 6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← large.mul i1 a
    let a1 ← Array.update out i i2
    ok (cont (iter1, self, a1))

/-- [seed_engine::large::{seed_engine::large::Six}::scale]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (a : Std.U64)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, self1, out1) => large.Six.scale_loop.body a iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::large::{seed_engine::large::Six}::scale]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.scale (self : large.Six) (a : Std.U64) : Result large.Six := do
  let out := Array.repeat 6#usize 0#u64
  let out1 ←
    large.Six.scale_loop { start := 0#usize, «end» := 6#usize } self a out
  ok out1

/-- [seed_engine::large::{seed_engine::large::Six}::times]: loop body 1:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.times_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : large.Six)
  (b : large.Six) (wide : Array Std.U128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six × large.Six
    × (Array Std.U128 12#usize)) (large.Six × large.Six × (Array Std.U128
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

/-- [seed_engine::large::{seed_engine::large::Six}::times]: loop 1:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (b : large.Six)
  (wide : Array Std.U128 12#usize) (i : Std.Usize) :
  Result (large.Six × large.Six × (Array Std.U128 12#usize))
  := do
  loop
    (fun (iter1, self1, b1, wide1) => large.Six.times_loop0_loop0.body i iter1
      self1 b1 wide1)
    (iter, self, b, wide)

/-- [seed_engine::large::{seed_engine::large::Six}::times]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.times_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (b : large.Six)
  (wide : Array Std.U128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six × large.Six
    × (Array Std.U128 12#usize)) (Array Std.U128 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let (self1, b1, wide1) ←
      large.Six.times_loop0_loop0 { start := 0#usize, «end» := 6#usize } self b
        wide i
    ok (cont (iter1, self1, b1, wide1))

/-- [seed_engine::large::{seed_engine::large::Six}::times]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.times_loop0
  (iter : core.ops.range.Range Std.Usize) (self : large.Six) (b : large.Six)
  (wide : Array Std.U128 12#usize) :
  Result (Array Std.U128 12#usize)
  := do
  loop
    (fun (iter1, self1, b1, wide1) => large.Six.times_loop0.body iter1 self1 b1
      wide1)
    (iter, self, b, wide)

/-- [seed_engine::large::{seed_engine::large::Six}::times]: loop body 2:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.times_loop1.body
  (wide : Array Std.U128 12#usize) (iter : core.ops.range.Range Std.Usize)
  (out : large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six) large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize wide i
    let i2 ← 6#usize + i
    let i3 ← Array.index_usize wide i2
    let i4 ← lift (UScalar.cast .U128 large.TWIST)
    let i5 ← lift (core.num.U128.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U128.wrapping_add i1 i5)
    let i7 ← large.reduce i6
    let a ← Array.update out i i7
    ok (cont (iter1, a))

/-- [seed_engine::large::{seed_engine::large::Six}::times]: loop 2:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.times_loop1
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U128 12#usize)
  (out : large.Six) :
  Result large.Six
  := do
  loop
    (fun (iter1, out1) => large.Six.times_loop1.body wide iter1 out1)
    (iter, out)

/-- [seed_engine::large::{seed_engine::large::Six}::times]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.times (self : large.Six) (b : large.Six) : Result large.Six := do
  let wide := Array.repeat 12#usize 0#u128
  let wide1 ←
    large.Six.times_loop0 { start := 0#usize, «end» := 6#usize } self b wide
  let out ← large.Six.Insts.CoreDefaultDefault.default
  large.Six.times_loop1 { start := 0#usize, «end» := 6#usize } wide1 out

/-- [seed_engine::large::{seed_engine::large::Six}::draw]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.draw
  (s : mldsa.keccak.Stream) : Result (large.Six × mldsa.keccak.Stream) := do
  let (i, s1) ← large.draw s
  let (i1, s2) ← large.draw s1
  let (i2, s3) ← large.draw s2
  let (i3, s4) ← large.draw s3
  let (i4, s5) ← large.draw s4
  let (i5, s6) ← large.draw s5
  ok (Array.make 6#usize [ i, i1, i2, i3, i4, i5 ], s6)

/-- [seed_engine::large::{seed_engine::large::Six}::encode]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.encode
  (self : large.Six) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self)
  wire.put_wide out s 49#usize

/-- [seed_engine::large::take]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.take_loop.body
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
    let i2 ← large.P
    ok (cont (iter1, good && (i1 < i2)))

/-- [seed_engine::large::take]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.take_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => large.take_loop.body out iter1 good1)
    (iter, good)

/-- [seed_engine::large::take]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.take
  (b : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let r ← wire.take_wide b count 49#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let good ← large.take_loop { start := 0#usize, «end» := count } val true
    if good
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual

/-- [seed_engine::large::{seed_engine::large::Six}::decode]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.Six.decode
  (b : Slice Std.U8) : Result (core.result.Result large.Six Abort) := do
  let r ← large.take b 6#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let s1 ← large.Six.of s
    ok (core.result.Result.Ok s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      large.Six (core.convert.FromSame Abort) residual

/-- [seed_engine::large::elements]: loop body 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.elements_loop.body
  (v : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    large.Six)) (alloc.vec.Vec large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 6#usize * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) v
        { start := i1 }
    let s1 ← large.Six.of s
    let out1 ← alloc.vec.Vec.push out s1
    ok (cont (iter1, out1))

/-- [seed_engine::large::elements]: loop 0:
    Source: 'seed-engine/src/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.elements_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U64)
  (out : alloc.vec.Vec large.Six) :
  Result (alloc.vec.Vec large.Six)
  := do
  loop
    (fun (iter1, out1) => large.elements_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::large::elements]:
    Source: 'seed-engine/src/large.rs' -/
def _root_.seed_engine.large.elements (v : Slice Std.U64) : Result (alloc.vec.Vec large.Six) := do
  let i := Slice.len v
  let i1 ← i / 6#usize
  let out := alloc.vec.Vec.with_capacity large.Six i1
  let i2 := Slice.len v
  let i3 ← i2 / 6#usize
  large.elements_loop { start := 0#usize, «end» := i3 } v out

end seed_engine
