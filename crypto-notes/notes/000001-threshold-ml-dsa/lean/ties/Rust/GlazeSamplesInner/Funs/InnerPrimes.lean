-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesInner.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Batch}::clone]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Batch.Insts.CoreCloneClone.clone
  (self : inner.primes.Batch) : Result inner.primes.Batch := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Batch}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Batch.Insts.CoreCloneClone : core.clone.Clone
  inner.primes.Batch := {
  clone := inner.primes.Batch.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::marker::Copy for glaze_lasting_samples::inner::primes::Batch}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Batch.Insts.CoreMarkerCopy : core.marker.Copy
  inner.primes.Batch := {
  cloneInst := inner.primes.Batch.Insts.CoreCloneClone
}

/-- [glaze_lasting_samples::inner::primes::{impl core::default::Default for glaze_lasting_samples::inner::primes::Batch}::default]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Batch.Insts.CoreDefaultDefault.default
  : Result inner.primes.Batch := do
  let a ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      8#usize core.default.DefaultU32)
  ok a

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::default::Default for glaze_lasting_samples::inner::primes::Batch}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Batch.Insts.CoreDefaultDefault : core.default.Default
  inner.primes.Batch := {
  default := inner.primes.Batch.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl zeroize::DefaultIsZeroes for glaze_lasting_samples::inner::primes::Batch}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Batch.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  inner.primes.Batch := {
  coremarkerCopyInst := inner.primes.Batch.Insts.CoreMarkerCopy
  coredefaultDefaultInst := inner.primes.Batch.Insts.CoreDefaultDefault
}

/-- [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Pairs}::clone]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Pairs.Insts.CoreCloneClone.clone
  (self : inner.primes.Pairs) : Result inner.primes.Pairs := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Pairs}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Pairs.Insts.CoreCloneClone : core.clone.Clone
  inner.primes.Pairs := {
  clone := inner.primes.Pairs.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::marker::Copy for glaze_lasting_samples::inner::primes::Pairs}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Pairs.Insts.CoreMarkerCopy : core.marker.Copy
  inner.primes.Pairs := {
  cloneInst := inner.primes.Pairs.Insts.CoreCloneClone
}

/-- [glaze_lasting_samples::inner::primes::{impl core::default::Default for glaze_lasting_samples::inner::primes::Pairs}::default]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Pairs.Insts.CoreDefaultDefault.default
  : Result inner.primes.Pairs := do
  let a ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize core.default.DefaultU64)
  ok a

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::default::Default for glaze_lasting_samples::inner::primes::Pairs}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Pairs.Insts.CoreDefaultDefault : core.default.Default
  inner.primes.Pairs := {
  default := inner.primes.Pairs.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl zeroize::DefaultIsZeroes for glaze_lasting_samples::inner::primes::Pairs}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Pairs.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  inner.primes.Pairs := {
  coremarkerCopyInst := inner.primes.Pairs.Insts.CoreMarkerCopy
  coredefaultDefaultInst := inner.primes.Pairs.Insts.CoreDefaultDefault
}

/-- [glaze_lasting_samples::inner::primes::paired]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.paired_loop.body
  (x : Array Std.U32 8#usize) (out : Array Std.U64 4#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 4#usize) × Std.Usize) (Array Std.U64
    4#usize))
  := do
  if k < 4#usize
  then
    let i ← 2#usize * k
    let i1 ← Array.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 2#usize * k
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize x i4
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← i6 <<< 32#i32
    let i8 ← lift (i2 ||| i7)
    let a ← Array.update out k i8
    let k1 ← k + 1#usize
    ok (cont (a, k1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::paired]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.paired_loop
  (x : Array Std.U32 8#usize) (out : Array Std.U64 4#usize) (k : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (out1, k1) => inner.primes.paired_loop.body x out1 k1)
    (out, k)

/-- [glaze_lasting_samples::inner::primes::paired]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.paired
  (x : Array Std.U32 8#usize) : Result (Array Std.U64 4#usize) := do
  let out := Array.repeat 4#usize 0#u64
  inner.primes.paired_loop x out 0#usize

/-- [glaze_lasting_samples::inner::primes::PRIMES]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.PRIMES : Array Std.U32 8#usize :=
  Array.make 8#usize [
    134215681#u32, 134212097#u32, 134210561#u32, 134203393#u32, 134176769#u32,
    134175233#u32, 134166017#u32, 134163457#u32
    ]

/-- [glaze_lasting_samples::inner::primes::ROOTS]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.ROOTS : Array Std.U32 8#usize :=
  Array.make 8#usize [
    76110079#u32, 117535966#u32, 93480128#u32, 28648184#u32, 131177228#u32,
    131854654#u32, 2309340#u32, 81379892#u32
    ]

/-- [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Factor}::clone]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Factor.Insts.CoreCloneClone.clone
  (self : inner.primes.Factor) : Result inner.primes.Factor := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Factor}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Factor.Insts.CoreCloneClone : core.clone.Clone
  inner.primes.Factor := {
  clone := inner.primes.Factor.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::marker::Copy for glaze_lasting_samples::inner::primes::Factor}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Factor.Insts.CoreMarkerCopy : core.marker.Copy
  inner.primes.Factor := {
  cloneInst := inner.primes.Factor.Insts.CoreCloneClone
}

/-- [glaze_lasting_samples::inner::primes::power]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.power_loop.body
  (p : Std.U64) (e : Std.U64) (out : Std.U64) (x : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64 × Std.U64) Std.U64)
  := do
  if e > 0#u64
  then
    let i ← lift (e &&& 1#u64)
    let out1 ← if i = 1#u64
               then do
                    let i1 ← out * x
                    i1 % p
               else ok out
    let i1 ← x * x
    let x1 ← i1 % p
    let e1 ← e >>> 1#i32
    ok (cont (e1, out1, x1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::power]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.power_loop
  (e : Std.U64) (p : Std.U64) (out : Std.U64) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (e1, out1, x1) => inner.primes.power_loop.body p e1 out1 x1)
    (e, out, x)

/-- [glaze_lasting_samples::inner::primes::power]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.power
  (x : Std.U64) (e : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let x1 ← x % p
  inner.primes.power_loop e p 1#u64 x1

/-- [glaze_lasting_samples::inner::primes::factor]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.factor_loop.body
  (w : Array Std.U64 8#usize) (out : Array (Array Std.U32 8#usize) 2#usize)
  (k : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U32 8#usize) 2#usize) × Std.Usize)
    (Array (Array Std.U32 8#usize) 2#usize))
  := do
  if k < 8#usize
  then
    let i ← Array.index_usize w k
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize w k
    let i3 ← i2 <<< 32#i32
    let i4 ← Array.index_usize inner.primes.PRIMES k
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← i3 / i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let (a, index_mut_back) ← Array.index_mut_usize out 0#usize
    let a1 ← Array.update a k i1
    let out1 := index_mut_back a1
    let (a2, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let a3 ← Array.update a2 k i7
    let k1 ← k + 1#usize
    let a4 := index_mut_back1 a3
    ok (cont (a4, k1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::factor]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.factor_loop
  (w : Array Std.U64 8#usize) (out : Array (Array Std.U32 8#usize) 2#usize)
  (k : Std.Usize) :
  Result (Array (Array Std.U32 8#usize) 2#usize)
  := do
  loop
    (fun (out1, k1) => inner.primes.factor_loop.body w out1 k1)
    (out, k)

/-- [glaze_lasting_samples::inner::primes::factor]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.factor
  (w : Array Std.U64 8#usize) : Result inner.primes.Factor := do
  let a := Array.repeat 8#usize 0#u32
  let out := Array.repeat 2#usize a
  let out1 ← inner.primes.factor_loop w out 0#usize
  ok out1

/-- [glaze_lasting_samples::inner::primes::turns]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.turns_loop0_loop0.body
  (negated : Bool) (m : Std.Usize) (w : Array Std.U64 8#usize) (k : Std.Usize)
  :
  Result (ControlFlow ((Array Std.U64 8#usize) × Std.Usize) (Array Std.U64
    8#usize))
  := do
  if k < 8#usize
  then
    let i ← Array.index_usize inner.primes.ROOTS k
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (UScalar.cast .U8 m)
    let i3 ← core.num.U8.reverse_bits i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← Array.index_usize inner.primes.PRIMES k
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← inner.primes.power i1 i4 i6
    let (_, index_mut_back) ← Array.index_mut_usize w k
    let w1 ←
      if negated
      then
        do
        let i8 ← Array.index_usize inner.primes.PRIMES k
        let i9 ← lift (UScalar.cast .U64 i8)
        let w2 := index_mut_back i7
        let i10 ← Array.index_usize w2 k
        let i11 ← i9 - i10
        Array.update w2 k i11
      else ok (index_mut_back i7)
    let k1 ← k + 1#usize
    ok (cont (w1, k1))
  else ok (done w)

/-- [glaze_lasting_samples::inner::primes::turns]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.turns_loop0_loop0
  (negated : Bool) (m : Std.Usize) (w : Array Std.U64 8#usize) (k : Std.Usize)
  :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (w1, k1) => inner.primes.turns_loop0_loop0.body negated m w1 k1)
    (w, k)

/-- [glaze_lasting_samples::inner::primes::turns]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.turns_loop0.body
  (negated : Bool) (out : Array inner.primes.Factor 256#usize) (m : Std.Usize)
  :
  Result (ControlFlow ((Array inner.primes.Factor 256#usize) × Std.Usize)
    (Array inner.primes.Factor 256#usize))
  := do
  if m < params.DEGREE
  then
    let w := Array.repeat 8#usize 0#u64
    let w1 ← inner.primes.turns_loop0_loop0 negated m w 0#usize
    let f ← inner.primes.factor w1
    let a ← Array.update out m f
    let m1 ← m + 1#usize
    ok (cont (a, m1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::turns]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.turns_loop0
  (negated : Bool) (out : Array inner.primes.Factor 256#usize) (m : Std.Usize)
  :
  Result (Array inner.primes.Factor 256#usize)
  := do
  loop
    (fun (out1, m1) => inner.primes.turns_loop0.body negated out1 m1)
    (out, m)

/-- [glaze_lasting_samples::inner::primes::turns]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.turns
  (negated : Bool) : Result (Array inner.primes.Factor 256#usize) := do
  let a := Array.repeat 8#usize 0#u32
  let a1 := Array.repeat 2#usize a
  let out := Array.repeat 256#usize a1
  inner.primes.turns_loop0 negated out 0#usize

/-- [glaze_lasting_samples::inner::primes::constant]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.constant_loop0_loop0.body
  (k : Std.Usize) (p : Std.U64) (j : Std.Usize) (below : Std.U64) :
  Result (ControlFlow (Std.Usize × Std.U64) Std.U64)
  := do
  if j < 8#usize
  then
    let below1 ←
      if j != k
      then
        do
        let i ← Array.index_usize inner.primes.PRIMES j
        let i1 ← lift (UScalar.cast .U64 i)
        let i2 ← below * i1
        i2 % p
      else ok below
    let j1 ← j + 1#usize
    ok (cont (j1, below1))
  else ok (done below)

/-- [glaze_lasting_samples::inner::primes::constant]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.constant_loop0_loop0
  (k : Std.Usize) (p : Std.U64) (j : Std.Usize) (below : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (j1, below1) => inner.primes.constant_loop0_loop0.body k p j1 below1)
    (j, below)

/-- [glaze_lasting_samples::inner::primes::constant]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.constant_loop0.body
  (shift : Std.U64) (scaled : Bool) (out : Array Std.U64 8#usize)
  (k : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 8#usize) × Std.Usize) (Array Std.U64
    8#usize))
  := do
  if k < 8#usize
  then
    let i ← Array.index_usize inner.primes.PRIMES k
    let p ← lift (UScalar.cast .U64 i)
    let below ← lift (UScalar.cast .U64 params.DEGREE)
    let below1 ← inner.primes.constant_loop0_loop0 k p 0#usize below
    let i1 ← inner.primes.power 2#u64 shift p
    let i2 ←
      if scaled
      then do
           let i3 ← p - 2#u64
           inner.primes.power below1 i3 p
      else ok 1#u64
    let i3 ← i1 * i2
    let i4 ← i3 % p
    let a ← Array.update out k i4
    let k1 ← k + 1#usize
    ok (cont (a, k1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::constant]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.constant_loop0
  (shift : Std.U64) (scaled : Bool) (out : Array Std.U64 8#usize)
  (k : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (out1, k1) => inner.primes.constant_loop0.body shift scaled out1 k1)
    (out, k)

/-- [glaze_lasting_samples::inner::primes::constant]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.constant
  (shift : Std.U64) (scaled : Bool) : Result (Array Std.U64 8#usize) := do
  let out := Array.repeat 8#usize 0#u64
  inner.primes.constant_loop0 shift scaled out 0#usize

/-- [glaze_lasting_samples::inner::primes::others]: loop body 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.others_loop0_loop0_loop0.body
  (next : moulin_mpc.ring.int192.I192) :
  Result (ControlFlow moulin_mpc.ring.int192.I192 moulin_mpc.ring.int192.I192)
  := do
  let i ← wide.Q2
  let i1 ← moulin_mpc.ring.int192.I192.less next i
  if i1 = 0#u64
  then
    let i2 ← wide.Q2
    let next1 ← moulin_mpc.ring.int192.I192.sub next i2
    ok (cont next1)
  else ok (done next)

/-- [glaze_lasting_samples::inner::primes::others]: loop 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.others_loop0_loop0_loop0
  (next : moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  loop
    (fun next1 => inner.primes.others_loop0_loop0_loop0.body next1)
    next

/-- [glaze_lasting_samples::inner::primes::others]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.others_loop0_loop0.body
  (k : Std.Usize) (out : moulin_mpc.ring.int192.I192) (j : Std.Usize)
  (bit : Std.I32) (next : moulin_mpc.ring.int192.I192) :
  Result (ControlFlow (Std.I32 × moulin_mpc.ring.int192.I192)
    moulin_mpc.ring.int192.I192)
  := do
  if bit > 0#i32
  then
    if j != k
    then
      let bit1 ← bit - 1#i32
      let i ← moulin_mpc.ring.int192.I192.add next next
      let i1 ← Array.index_usize inner.primes.PRIMES j
      let i2 ← i1 >>> bit1
      let i3 ← lift (i2 &&& 1#u32)
      let i4 ← lift (UScalar.cast .U64 i3)
      let i5 ← moulin_mpc.ring.int192.I192.mul_u64 out i4
      let next1 ← moulin_mpc.ring.int192.I192.add i i5
      let next2 ← inner.primes.others_loop0_loop0_loop0 next1
      ok (cont (bit1, next2))
    else ok (done next)
  else ok (done next)

/-- [glaze_lasting_samples::inner::primes::others]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.others_loop0_loop0
  (k : Std.Usize) (out : moulin_mpc.ring.int192.I192) (j : Std.Usize)
  (bit : Std.I32) (next : moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  loop
    (fun (bit1, next1) => inner.primes.others_loop0_loop0.body k out j bit1
      next1)
    (bit, next)

/-- [glaze_lasting_samples::inner::primes::others]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.others_loop0.body
  (k : Std.Usize) (out : moulin_mpc.ring.int192.I192) (j : Std.Usize) :
  Result (ControlFlow (moulin_mpc.ring.int192.I192 × Std.Usize)
    moulin_mpc.ring.int192.I192)
  := do
  if j < 8#usize
  then
    let next ←
      inner.primes.others_loop0_loop0 k out j 27#i32
        moulin_mpc.ring.int192.I192.ZERO
    let out1 ← if j != k
               then ok next
               else ok out
    let j1 ← j + 1#usize
    ok (cont (out1, j1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::others]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.others_loop0
  (k : Std.Usize) (out : moulin_mpc.ring.int192.I192) (j : Std.Usize) :
  Result moulin_mpc.ring.int192.I192
  := do
  loop
    (fun (out1, j1) => inner.primes.others_loop0.body k out1 j1)
    (out, j)

/-- [glaze_lasting_samples::inner::primes::others]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.others
  (k : Std.Usize) : Result moulin_mpc.ring.int192.I192 := do
  inner.primes.others_loop0 k moulin_mpc.ring.int192.I192.ONE 0#usize

/-- [glaze_lasting_samples::inner::primes::limbs]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.limbs_loop.body
  (x : moulin_mpc.ring.int192.I192) (out : Array Std.U32 8#usize)
  (j : Std.Usize) :
  Result (ControlFlow ((Array Std.U32 8#usize) × Std.Usize) (Array Std.U32
    8#usize))
  := do
  if j < 6#usize
  then
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← 30#u32 * i
    let i2 ← moulin_mpc.ring.int192.I192.shr x i1
    let i3 ← Array.index_usize i2 0#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← 1#u32 <<< 30#i32
    let i6 ← i5 - 1#u32
    let i7 ← lift (i4 &&& i6)
    let a ← Array.update out j i7
    let j1 ← j + 1#usize
    ok (cont (a, j1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::limbs]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.limbs_loop
  (x : moulin_mpc.ring.int192.I192) (out : Array Std.U32 8#usize)
  (j : Std.Usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (out1, j1) => inner.primes.limbs_loop.body x out1 j1)
    (out, j)

/-- [glaze_lasting_samples::inner::primes::limbs]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.limbs
  (x : moulin_mpc.ring.int192.I192) : Result (Array Std.U32 8#usize) := do
  let out := Array.repeat 8#usize 0#u32
  inner.primes.limbs_loop x out 0#usize

/-- [glaze_lasting_samples::inner::primes::weights]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.weights_loop.body
  (out : Array (Array Std.U64 4#usize) 8#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U64 4#usize) 8#usize) × Std.Usize)
    (Array (Array Std.U64 4#usize) 8#usize))
  := do
  if k < 8#usize
  then
    let i ← inner.primes.others k
    let row ← inner.primes.limbs i
    let i1 ← 1#u64 <<< 58#i32
    let i2 ← Array.index_usize inner.primes.PRIMES k
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i1 / i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let row1 ← Array.update row 6#usize i5
    let a ← inner.primes.paired row1
    let a1 ← Array.update out k a
    let k1 ← k + 1#usize
    ok (cont (a1, k1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::weights]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.weights_loop
  (out : Array (Array Std.U64 4#usize) 8#usize) (k : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  loop
    (fun (out1, k1) => inner.primes.weights_loop.body out1 k1)
    (out, k)

/-- [glaze_lasting_samples::inner::primes::weights]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.weights : Result (Array (Array Std.U64 4#usize) 8#usize) := do
  let a := Array.repeat 4#usize 0#u64
  let out := Array.repeat 8#usize a
  inner.primes.weights_loop out 0#usize

/-- [glaze_lasting_samples::inner::primes::words]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.words_loop.body
  (out : Array (Array Std.U64 4#usize) 6#usize) (j : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U64 4#usize) 6#usize) × Std.Usize)
    (Array (Array Std.U64 4#usize) 6#usize))
  := do
  if j < 6#usize
  then
    let i ← lift (UScalar.cast .U64 j)
    let i1 ← 32#u64 * i
    let a ← inner.primes.constant i1 false
    let f ← inner.primes.factor a
    let a1 ← Array.index_usize f 0#usize
    let a2 ← inner.primes.paired a1
    let a3 ← Array.update out j a2
    let j1 ← j + 1#usize
    ok (cont (a3, j1))
  else ok (done out)

/-- [glaze_lasting_samples::inner::primes::words]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.words_loop
  (out : Array (Array Std.U64 4#usize) 6#usize) (j : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 6#usize)
  := do
  loop
    (fun (out1, j1) => inner.primes.words_loop.body out1 j1)
    (out, j)

/-- [glaze_lasting_samples::inner::primes::words]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.words : Result (Array (Array Std.U64 4#usize) 6#usize) := do
  let a := Array.repeat 4#usize 0#u64
  let out := Array.repeat 6#usize a
  inner.primes.words_loop out 0#usize

/-- [glaze_lasting_samples::inner::primes::FORWARD]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.FORWARD : Result (Array inner.primes.Factor 256#usize) :=
  inner.primes.turns false

/-- [glaze_lasting_samples::inner::primes::BACKWARD]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.BACKWARD : Result (Array inner.primes.Factor 256#usize) :=
  inner.primes.turns true

/-- [glaze_lasting_samples::inner::primes::PLAIN]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.PLAIN : Result (Array inner.primes.Factor 2#usize) := do
  let a ← inner.primes.constant 0#u64 false
  let f ← inner.primes.factor a
  let a1 ← inner.primes.constant 32#u64 false
  let f1 ← inner.primes.factor a1
  ok (Array.make 2#usize [ f, f1 ])

/-- [glaze_lasting_samples::inner::primes::SCALED]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.SCALED : Result (Array inner.primes.Factor 2#usize) := do
  let a ← inner.primes.constant 0#u64 true
  let f ← inner.primes.factor a
  let a1 ← inner.primes.constant 32#u64 true
  let f1 ← inner.primes.factor a1
  ok (Array.make 2#usize [ f, f1 ])

/-- [glaze_lasting_samples::inner::primes::WEIGHTS]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.WEIGHTS : Result (Array (Array Std.U64 4#usize) 8#usize) :=
  inner.primes.weights

/-- [glaze_lasting_samples::inner::primes::ALL]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.ALL : Result (Array Std.U64 4#usize) := do
  let i ← inner.primes.others 8#usize
  let i1 ← wide.Q2
  let i2 ← moulin_mpc.ring.int192.I192.sub i1 i
  let a ← inner.primes.limbs i2
  inner.primes.paired a

/-- [glaze_lasting_samples::inner::primes::WORDS]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.primes.WORDS : Result (Array (Array Std.U64 4#usize) 6#usize) :=
  inner.primes.words

/-- [glaze_lasting_samples::inner::primes::apart]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.apart : Result Unit := do
  core.hint.black_box ()

/-- [glaze_lasting_samples::inner::primes::times]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.times_loop.body
  (x : Array Std.U32 8#usize) (iter : core.ops.range.Range Std.Usize)
  (w : inner.primes.Factor) (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × inner.primes.Factor ×
    (Array Std.U32 8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← lift (UScalar.cast .U64 i)
    let a ← Array.index_usize w 1#usize
    let i2 ← Array.index_usize a k
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let i5 ← i4 >>> 32#i32
    let quotient ← lift (UScalar.cast .U32 i5)
    let i6 ← Array.index_usize x k
    let a1 ← Array.index_usize w 0#usize
    let i7 ← Array.index_usize a1 k
    let i8 ← lift (core.num.U32.wrapping_mul i6 i7)
    let i9 ← Array.index_usize inner.primes.PRIMES k
    let i10 ← lift (core.num.U32.wrapping_mul quotient i9)
    let i11 ← lift (core.num.U32.wrapping_sub i8 i10)
    let a2 ← Array.update out k i11
    ok (cont (iter1, w, a2))

/-- [glaze_lasting_samples::inner::primes::times]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.times_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 8#usize)
  (w : inner.primes.Factor) (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, w1, out1) => inner.primes.times_loop.body x iter1 w1 out1)
    (iter, w, out)

/-- [glaze_lasting_samples::inner::primes::times]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.times
  (x : Array Std.U32 8#usize) (w : inner.primes.Factor) :
  Result (Array Std.U32 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u32
  inner.primes.times_loop { start := 0#usize, «end» := 8#usize } x w out

/-- [glaze_lasting_samples::inner::primes::less]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.less_loop.body
  (x : Array Std.U32 8#usize) (m : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← Array.index_usize inner.primes.PRIMES k
    let i2 ← m * i1
    let y ← lift (core.num.U32.wrapping_sub i i2)
    let i3 ← lift (UScalar.hcast .I32 y)
    let i4 ← i3 >>> 31#i32
    let i5 ← lift (IScalar.hcast .U32 i4)
    let i6 ← Array.index_usize inner.primes.PRIMES k
    let i7 ← m * i6
    let i8 ← lift (i5 &&& i7)
    let i9 ← lift (core.num.U32.wrapping_add y i8)
    let a ← Array.update out k i9
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::inner::primes::less]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.less_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 8#usize)
  (m : Std.U32) (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => inner.primes.less_loop.body x m iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::primes::less]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.less
  (x : Array Std.U32 8#usize) (m : Std.U32) :
  Result (Array Std.U32 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u32
  inner.primes.less_loop { start := 0#usize, «end» := 8#usize } x m out

/-- [glaze_lasting_samples::inner::primes::add]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.add_loop.body
  (x : Array Std.U64 4#usize) (y : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 2#usize)) (Array (Array Std.U64 4#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let a ← Array.index_usize sums 0#usize
    let i ← Array.index_usize a k
    let i1 ← Array.index_usize x k
    let i2 ← lift (i1 &&& 4294967295#u64)
    let i3 ← Array.index_usize y k
    let i4 ← lift (i3 &&& 4294967295#u64)
    let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
    let i6 ← lift (core.num.U64.wrapping_add i i5)
    let (a1, index_mut_back) ← Array.index_mut_usize sums 0#usize
    let a2 ← Array.update a1 k i6
    let sums1 := index_mut_back a2
    let a3 ← Array.index_usize sums1 1#usize
    let i7 ← Array.index_usize a3 k
    let i8 ← Array.index_usize x k
    let i9 ← i8 >>> 32#i32
    let i10 ← Array.index_usize y k
    let i11 ← i10 >>> 32#i32
    let i12 ← lift (core.num.U64.wrapping_mul i9 i11)
    let i13 ← lift (core.num.U64.wrapping_add i7 i12)
    let (a4, index_mut_back1) ← Array.index_mut_usize sums1 1#usize
    let a5 ← Array.update a4 k i13
    let a6 := index_mut_back1 a5
    ok (cont (iter1, a6))

/-- [glaze_lasting_samples::inner::primes::add]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.add_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 2#usize) (x : Array Std.U64 4#usize)
  (y : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 2#usize)
  := do
  loop
    (fun (iter1, sums1) => inner.primes.add_loop.body x y iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_samples::inner::primes::add]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.add
  (sums : Array (Array Std.U64 4#usize) 2#usize) (x : Array Std.U64 4#usize)
  (y : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 2#usize)
  := do
  inner.primes.add_loop { start := 0#usize, «end» := 4#usize } sums x y

/-- [glaze_lasting_samples::inner::primes::add_times]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.add_times_loop.body
  (x : Std.U64) (y : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 2#usize)) (Array (Array Std.U64 4#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let a ← Array.index_usize sums 0#usize
    let i ← Array.index_usize a k
    let i1 ← lift (x &&& 4294967295#u64)
    let i2 ← Array.index_usize y k
    let i3 ← lift (i2 &&& 4294967295#u64)
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let i5 ← lift (core.num.U64.wrapping_add i i4)
    let (a1, index_mut_back) ← Array.index_mut_usize sums 0#usize
    let a2 ← Array.update a1 k i5
    let sums1 := index_mut_back a2
    let a3 ← Array.index_usize sums1 1#usize
    let i6 ← Array.index_usize a3 k
    let i7 ← lift (x &&& 4294967295#u64)
    let i8 ← Array.index_usize y k
    let i9 ← i8 >>> 32#i32
    let i10 ← lift (core.num.U64.wrapping_mul i7 i9)
    let i11 ← lift (core.num.U64.wrapping_add i6 i10)
    let (a4, index_mut_back1) ← Array.index_mut_usize sums1 1#usize
    let a5 ← Array.update a4 k i11
    let a6 := index_mut_back1 a5
    ok (cont (iter1, a6))

/-- [glaze_lasting_samples::inner::primes::add_times]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.add_times_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 2#usize) (x : Std.U64)
  (y : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 2#usize)
  := do
  loop
    (fun (iter1, sums1) => inner.primes.add_times_loop.body x y iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_samples::inner::primes::add_times]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.add_times
  (sums : Array (Array Std.U64 4#usize) 2#usize) (x : Std.U64)
  (y : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 2#usize)
  := do
  inner.primes.add_times_loop { start := 0#usize, «end» := 4#usize } sums x y

/-- [glaze_lasting_samples::inner::primes::reduced]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.reduced_loop0.body
  (sums : Array (Array Std.U64 4#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U32 8#usize)
  (high : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize) × (Array Std.U32 8#usize)) ((Array Std.U32 8#usize) × (Array
    Std.U32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some k =>
    let i ← k % 2#usize
    let i1 ← k / 2#usize
    let a ← Array.index_usize sums i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← k % 2#usize
    let i5 ← k / 2#usize
    let a1 ← Array.index_usize sums i4
    let i6 ← Array.index_usize a1 i5
    let i7 ← i6 >>> 32#i32
    let i8 ← lift (UScalar.cast .U32 i7)
    let a2 ← Array.update low k i3
    let a3 ← Array.update high k i8
    ok (cont (iter1, a2, a3))

/-- [glaze_lasting_samples::inner::primes::reduced]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.reduced_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 2#usize) (low : Array Std.U32 8#usize)
  (high : Array Std.U32 8#usize) :
  Result ((Array Std.U32 8#usize) × (Array Std.U32 8#usize))
  := do
  loop
    (fun (iter1, low1, high1) => inner.primes.reduced_loop0.body sums iter1
      low1 high1)
    (iter, low, high)

/-- [glaze_lasting_samples::inner::primes::reduced]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.reduced_loop1.body
  (high : Array Std.U32 8#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some k =>
    let i ← Array.index_usize low k
    let i1 ← Array.index_usize high k
    let i2 ← lift (core.num.U32.wrapping_add i i1)
    let a ← Array.update low k i2
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::inner::primes::reduced]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.reduced_loop1
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U32 8#usize)
  (high : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, low1) => inner.primes.reduced_loop1.body high iter1 low1)
    (iter, low)

/-- [glaze_lasting_samples::inner::primes::reduced]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.reduced
  (sums : Array (Array Std.U64 4#usize) 2#usize)
  («by» : Array inner.primes.Factor 2#usize) :
  Result (Array Std.U32 8#usize)
  := do
  let low := Array.repeat 8#usize 0#u32
  let high := Array.repeat 8#usize 0#u32
  let (low1, high1) ←
    inner.primes.reduced_loop0 { start := 0#usize, «end» := 8#usize } sums low
      high
  let f ← Array.index_usize «by» 0#usize
  let low2 ← inner.primes.times low1 f
  let f1 ← Array.index_usize «by» 1#usize
  let high2 ← inner.primes.times high1 f1
  let low3 ←
    inner.primes.reduced_loop1 { start := 0#usize, «end» := 8#usize } low2
      high2
  inner.primes.less low3 2#u32

/-- [glaze_lasting_samples::inner::primes::cross]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.cross_loop.body
  (x : Array Std.U32 8#usize) (t : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U32 8#usize)
  (high : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize) × (Array Std.U32 8#usize)) ((Array Std.U32 8#usize) × (Array
    Std.U32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← Array.index_usize t k
    let i2 ← lift (core.num.U32.wrapping_add i i1)
    let a ← Array.update low k i2
    let i3 ← Array.index_usize x k
    let i4 ← Array.index_usize inner.primes.PRIMES k
    let i5 ← 2#u32 * i4
    let i6 ← lift (core.num.U32.wrapping_add i3 i5)
    let i7 ← Array.index_usize t k
    let i8 ← lift (core.num.U32.wrapping_sub i6 i7)
    let a1 ← Array.update high k i8
    ok (cont (iter1, a, a1))

/-- [glaze_lasting_samples::inner::primes::cross]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.cross_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 8#usize)
  (t : Array Std.U32 8#usize) (low : Array Std.U32 8#usize)
  (high : Array Std.U32 8#usize) :
  Result ((Array Std.U32 8#usize) × (Array Std.U32 8#usize))
  := do
  loop
    (fun (iter1, low1, high1) => inner.primes.cross_loop.body x t iter1 low1
      high1)
    (iter, low, high)

/-- [glaze_lasting_samples::inner::primes::cross]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.cross
  (x : Array Std.U32 8#usize) (y : Array Std.U32 8#usize)
  (w : inner.primes.Factor) :
  Result ((Array Std.U32 8#usize) × (Array Std.U32 8#usize))
  := do
  let t ← inner.primes.times y w
  let low := Array.repeat 8#usize 0#u32
  let high := Array.repeat 8#usize 0#u32
  inner.primes.cross_loop { start := 0#usize, «end» := 8#usize } x t low high

/-- [glaze_lasting_samples::inner::BATCH]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.inner.BATCH : Std.Usize := 4#usize

/-- [glaze_lasting_samples::inner::primes::forward]: loop body 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0_loop0_loop0_loop0.body
  (w : inner.primes.Factor) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : Slice inner.primes.Batch)
  (high : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)) ((Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some c =>
    inner.primes.apart
    let b ← Slice.index_usize low j
    let a ← Array.index_usize b c
    let b1 ← Slice.index_usize high j
    let a1 ← Array.index_usize b1 c
    let (a2, a3) ← inner.primes.cross a a1 w
    let (b2, index_mut_back) ← Slice.index_mut_usize low j
    let a4 ← Array.update b2 c a2
    let (b3, index_mut_back1) ← Slice.index_mut_usize high j
    let a5 ← Array.update b3 c a3
    let s := index_mut_back1 a5
    let s1 := index_mut_back a4
    ok (cont (iter1, s1, s))

/-- [glaze_lasting_samples::inner::primes::forward]: loop 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (low : Slice inner.primes.Batch)
  (high : Slice inner.primes.Batch) (w : inner.primes.Factor) (j : Std.Usize) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Batch))
  := do
  loop
    (fun (iter1, low1, high1) =>
      inner.primes.forward_loop0_loop0_loop0_loop0.body w j iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting_samples::inner::primes::forward]: loop body 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0_loop0_loop0.body
  (w : inner.primes.Factor) (iter : core.ops.range.Range Std.Usize)
  (low : Slice inner.primes.Batch) (high : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)) ((Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let (low1, high1) ←
      inner.primes.forward_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := inner.BATCH } low high w j
    ok (cont (iter1, low1, high1))

/-- [glaze_lasting_samples::inner::primes::forward]: loop 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (low : Slice inner.primes.Batch)
  (high : Slice inner.primes.Batch) (w : inner.primes.Factor) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Batch))
  := do
  loop
    (fun (iter1, low1, high1) => inner.primes.forward_loop0_loop0_loop0.body w
      iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting_samples::inner::primes::forward]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0_loop0.body
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch)) (Slice inner.primes.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some block =>
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← 2#usize * len
    let i3 ← block + 1#usize
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice inner.primes.Batch) a
        { start := i1, «end» := i4 }
    let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut s len
    let a1 ← inner.primes.FORWARD
    let i5 ← 2#usize * len
    let i6 ← params.DEGREE / i5
    let i7 ← i6 + block
    let w ← Array.index_usize a1 i7
    let (low1, high1) ←
      inner.primes.forward_loop0_loop0_loop0 { start := 0#usize, «end» := len }
        low high w
    let s1 := split_at_mut_back (low1, high1)
    let a2 := index_mut_back s1
    ok (cont (iter1, a2))

/-- [glaze_lasting_samples::inner::primes::forward]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice inner.primes.Batch)
  (len : Std.Usize) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (iter1, a1) => inner.primes.forward_loop0_loop0.body len iter1 a1)
    (iter, a)

/-- [glaze_lasting_samples::inner::primes::forward]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0.body
  (last : Std.Usize) (a : Slice inner.primes.Batch) (len : Std.Usize) :
  Result (ControlFlow ((Slice inner.primes.Batch) × Std.Usize) (Slice
    inner.primes.Batch))
  := do
  if len >= last
  then
    let i ← 2#usize * len
    let i1 ← params.DEGREE / i
    let a1 ←
      inner.primes.forward_loop0_loop0 { start := 0#usize, «end» := i1 } a len
    let len1 ← len / 2#usize
    ok (cont (a1, len1))
  else ok (done a)

/-- [glaze_lasting_samples::inner::primes::forward]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.forward_loop0
  (a : Slice inner.primes.Batch) (len : Std.Usize) (last : Std.Usize) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (a1, len1) => inner.primes.forward_loop0.body last a1 len1)
    (a, len)

/-- [glaze_lasting_samples::inner::primes::forward]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.forward
  (a : Slice inner.primes.Batch) (len : Std.Usize) (last : Std.Usize) :
  Result (Slice inner.primes.Batch)
  := do
  inner.primes.forward_loop0 a len last

/-- [glaze_lasting_samples::inner::primes::backward]: loop body 4:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0_loop0_loop0_loop0.body
  (x : Array Std.U32 8#usize) (y : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 8#usize)
  (gap : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize) × (Array Std.U32 8#usize)) ((Array Std.U32 8#usize) × (Array
    Std.U32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, gap))
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← Array.index_usize y k
    let i2 ← lift (core.num.U32.wrapping_add i i1)
    let a ← Array.update sum k i2
    let i3 ← Array.index_usize x k
    let i4 ← Array.index_usize inner.primes.PRIMES k
    let i5 ← 2#u32 * i4
    let i6 ← lift (core.num.U32.wrapping_add i3 i5)
    let i7 ← Array.index_usize y k
    let i8 ← lift (core.num.U32.wrapping_sub i6 i7)
    let a1 ← Array.update gap k i8
    ok (cont (iter1, a, a1))

/-- [glaze_lasting_samples::inner::primes::backward]: loop 4:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 8#usize)
  (y : Array Std.U32 8#usize) (sum : Array Std.U32 8#usize)
  (gap : Array Std.U32 8#usize) :
  Result ((Array Std.U32 8#usize) × (Array Std.U32 8#usize))
  := do
  loop
    (fun (iter1, sum1, gap1) =>
      inner.primes.backward_loop0_loop0_loop0_loop0_loop0.body x y iter1 sum1
      gap1)
    (iter, sum, gap)

/-- [glaze_lasting_samples::inner::primes::backward]: loop body 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0_loop0_loop0.body
  (m : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (low : Slice inner.primes.Batch) (high : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)) ((Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some c =>
    inner.primes.apart
    let b ← Slice.index_usize low j
    let x ← Array.index_usize b c
    let b1 ← Slice.index_usize high j
    let y ← Array.index_usize b1 c
    let sum := Array.repeat 8#usize 0#u32
    let gap := Array.repeat 8#usize 0#u32
    let (sum1, gap1) ←
      inner.primes.backward_loop0_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } x y sum gap
    let a ← inner.primes.less sum1 2#u32
    let a1 ← inner.primes.BACKWARD
    let f ← Array.index_usize a1 m
    let a2 ← inner.primes.times gap1 f
    let (b2, index_mut_back) ← Slice.index_mut_usize low j
    let a3 ← Array.update b2 c a
    let (b3, index_mut_back1) ← Slice.index_mut_usize high j
    let a4 ← Array.update b3 c a2
    let s := index_mut_back1 a4
    let s1 := index_mut_back a3
    ok (cont (iter1, s1, s))

/-- [glaze_lasting_samples::inner::primes::backward]: loop 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (low : Slice inner.primes.Batch) (high : Slice inner.primes.Batch)
  (j : Std.Usize) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Batch))
  := do
  loop
    (fun (iter1, low1, high1) =>
      inner.primes.backward_loop0_loop0_loop0_loop0.body m j iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting_samples::inner::primes::backward]: loop body 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (low : Slice inner.primes.Batch) (high : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)) ((Slice
    inner.primes.Batch) × (Slice inner.primes.Batch)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let (low1, high1) ←
      inner.primes.backward_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := inner.BATCH } m low high j
    ok (cont (iter1, low1, high1))

/-- [glaze_lasting_samples::inner::primes::backward]: loop 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (low : Slice inner.primes.Batch) (high : Slice inner.primes.Batch) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Batch))
  := do
  loop
    (fun (iter1, low1, high1) => inner.primes.backward_loop0_loop0_loop0.body m
      iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting_samples::inner::primes::backward]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0.body
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Slice inner.primes.Batch) (m : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × Std.Usize) ((Slice inner.primes.Batch) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, m))
  | some block =>
    let m1 ← m - 1#usize
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← 2#usize * len
    let i3 ← block + 1#usize
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice inner.primes.Batch) a
        { start := i1, «end» := i4 }
    let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut s len
    let (low1, high1) ←
      inner.primes.backward_loop0_loop0_loop0
        { start := 0#usize, «end» := len } m1 low high
    let s1 := split_at_mut_back (low1, high1)
    let a1 := index_mut_back s1
    ok (cont (iter1, a1, m1))

/-- [glaze_lasting_samples::inner::primes::backward]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice inner.primes.Batch)
  (m : Std.Usize) (len : Std.Usize) :
  Result ((Slice inner.primes.Batch) × Std.Usize)
  := do
  loop
    (fun (iter1, a1, m1) => inner.primes.backward_loop0_loop0.body len iter1 a1
      m1)
    (iter, a, m)

/-- [glaze_lasting_samples::inner::primes::backward]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0.body
  (a : Slice inner.primes.Batch) (m : Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((Slice inner.primes.Batch) × Std.Usize × Std.Usize)
    (Slice inner.primes.Batch))
  := do
  if len < params.DEGREE
  then
    let i ← 2#usize * len
    let i1 ← params.DEGREE / i
    let (a1, m1) ←
      inner.primes.backward_loop0_loop0 { start := 0#usize, «end» := i1 } a m
        len
    let len1 ← len * 2#usize
    ok (cont (a1, m1, len1))
  else ok (done a)

/-- [glaze_lasting_samples::inner::primes::backward]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.backward_loop0
  (a : Slice inner.primes.Batch) (m : Std.Usize) (len : Std.Usize) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (a1, m1, len1) => inner.primes.backward_loop0.body a1 m1 len1)
    (a, m, len)

/-- [glaze_lasting_samples::inner::primes::backward]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.backward
  (a : Slice inner.primes.Batch) : Result (Slice inner.primes.Batch) := do
  inner.primes.backward_loop0 a params.DEGREE 1#usize

/-- [glaze_lasting_samples::inner::primes::short]: loop body 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.short_loop0_loop0_loop0.body
  (a : Std.U32) (b : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (low : Array Std.U32 8#usize) (high : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize) × (Array Std.U32 8#usize)) ((Array Std.U32 8#usize) × (Array
    Std.U32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some k =>
    let i ← Array.index_usize low k
    let i1 ← lift (core.num.U32.wrapping_add i a)
    let a1 ← Array.update low k i1
    let i2 ← Array.index_usize high k
    let i3 ← lift (core.num.U32.wrapping_add i2 b)
    let a2 ← Array.update high k i3
    ok (cont (iter1, a1, a2))

/-- [glaze_lasting_samples::inner::primes::short]: loop 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.short_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.U32) (b : Std.U32)
  (low : Array Std.U32 8#usize) (high : Array Std.U32 8#usize) :
  Result ((Array Std.U32 8#usize) × (Array Std.U32 8#usize))
  := do
  loop
    (fun (iter1, low1, high1) => inner.primes.short_loop0_loop0_loop0.body a b
      iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting_samples::inner::primes::short]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.short_loop0_loop0.body
  (x : Slice Std.I32) («at» : Array Std.Usize 4#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch)) (Slice inner.primes.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some c =>
    inner.primes.apart
    let i1 ← Array.index_usize «at» c
    let i2 ← i1 + i
    let i3 ← Slice.index_usize x i2
    let a ← lift (IScalar.hcast .U32 i3)
    let i4 ← Array.index_usize «at» c
    let i5 ← params.DEGREE / 2#usize
    let i6 ← i4 + i5
    let i7 ← i6 + i
    let i8 ← Slice.index_usize x i7
    let b ← lift (IScalar.hcast .U32 i8)
    let (low, high) ←
      inner.primes.short_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } a b inner.primes.PRIMES
        inner.primes.PRIMES
    let a1 ← inner.primes.FORWARD
    let f ← Array.index_usize a1 1#usize
    let (a2, a3) ← inner.primes.cross low high f
    let (b1, index_mut_back) ← Slice.index_mut_usize room i
    let a4 ← Array.update b1 c a2
    let i9 ← params.DEGREE / 2#usize
    let i10 ← i9 + i
    let room1 := index_mut_back a4
    let (b2, index_mut_back1) ← Slice.index_mut_usize room1 i10
    let a5 ← Array.update b2 c a3
    let s := index_mut_back1 a5
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::inner::primes::short]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.short_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32)
  («at» : Array Std.Usize 4#usize) (room : Slice inner.primes.Batch)
  (i : Std.Usize) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (iter1, room1) => inner.primes.short_loop0_loop0.body x «at» i iter1
      room1)
    (iter, room)

/-- [glaze_lasting_samples::inner::primes::short]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.short_loop0.body
  (x : Slice Std.I32) («at» : Array Std.Usize 4#usize)
  (iter : core.ops.range.Range Std.Usize) (room : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch)) (Slice inner.primes.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some i =>
    let room1 ←
      inner.primes.short_loop0_loop0 { start := 0#usize, «end» := inner.BATCH }
        x «at» room i
    ok (cont (iter1, room1))

/-- [glaze_lasting_samples::inner::primes::short]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.short_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32)
  («at» : Array Std.Usize 4#usize) (room : Slice inner.primes.Batch) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (iter1, room1) => inner.primes.short_loop0.body x «at» iter1 room1)
    (iter, room)

/-- [glaze_lasting_samples::inner::primes::short]: loop body 4:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.short_loop1_loop0.body
  (room : Slice inner.primes.Batch) (step : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice inner.primes.Pairs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Pairs)) (Slice inner.primes.Pairs))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    inner.primes.apart
    let i1 ← 2#usize * i
    let b ← Slice.index_usize room i1
    let a ← Array.index_usize b c
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let b1 ← Slice.index_usize room i3
    let a1 ← Array.index_usize b1 c
    let a2 ← inner.primes.FORWARD
    let i4 ← params.DEGREE / 2#usize
    let i5 ← i4 + i
    let f ← Array.index_usize a2 i5
    let (low, high) ← inner.primes.cross a a1 f
    let a3 ← inner.primes.paired low
    let a4 ← inner.primes.paired high
    let i6 ← step * 2#usize
    let i7 ← i6 * i
    let (p, index_mut_back) ← Slice.index_mut_usize out i7
    let a5 ← Array.update p c a3
    let i8 ← 2#usize * i
    let i9 ← i8 + 1#usize
    let i10 ← step * i9
    let out1 := index_mut_back a5
    let (p1, index_mut_back1) ← Slice.index_mut_usize out1 i10
    let a6 ← Array.update p1 c a4
    let s := index_mut_back1 a6
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::inner::primes::short]: loop 4:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.short_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (room : Slice inner.primes.Batch)
  (out : Slice inner.primes.Pairs) (step : Std.Usize) (i : Std.Usize) :
  Result (Slice inner.primes.Pairs)
  := do
  loop
    (fun (iter1, out1) => inner.primes.short_loop1_loop0.body room step i iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::primes::short]: loop body 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.short_loop1.body
  (room : Slice inner.primes.Batch) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice inner.primes.Pairs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Pairs)) (Slice inner.primes.Pairs))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      inner.primes.short_loop1_loop0 { start := 0#usize, «end» := inner.BATCH }
        room out step i
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::inner::primes::short]: loop 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.short_loop1
  (iter : core.ops.range.Range Std.Usize) (room : Slice inner.primes.Batch)
  (out : Slice inner.primes.Pairs) (step : Std.Usize) :
  Result (Slice inner.primes.Pairs)
  := do
  loop
    (fun (iter1, out1) => inner.primes.short_loop1.body room step iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::primes::short]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.short
  (x : Slice Std.I32) («at» : Array Std.Usize 4#usize)
  (room : Slice inner.primes.Batch) (out : Slice inner.primes.Pairs)
  (step : Std.Usize) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Pairs))
  := do
  let i ← params.DEGREE / 2#usize
  let room1 ←
    inner.primes.short_loop0 { start := 0#usize, «end» := i } x «at» room
  let i1 ← params.DEGREE / 4#usize
  let room2 ← inner.primes.forward room1 i1 2#usize
  let i2 ← params.DEGREE / 2#usize
  let out1 ←
    inner.primes.short_loop1 { start := 0#usize, «end» := i2 } room2 out step
  ok (room2, out1)

/-- [glaze_lasting_samples::inner::primes::public]: loop body 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.public_loop0_loop0_loop0.body
  (x : Slice moulin_mpc.ring.int192.I192) («at» : Array Std.Usize 4#usize)
  (i : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 2#usize)) (Array (Array Std.U64 4#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let i1 ← Array.index_usize «at» c
    let i2 ← i1 + i
    let i3 ← j / 2#usize
    let i4 ← Slice.index_usize x i2
    let i5 ← Array.index_usize i4 i3
    let i6 ← j % 2#usize
    let i7 ← 32#usize * i6
    let i8 ← i5 >>> i7
    let a ← inner.primes.WORDS
    let a1 ← Array.index_usize a j
    let sums1 ← inner.primes.add_times sums i8 a1
    ok (cont (iter1, sums1))

/-- [glaze_lasting_samples::inner::primes::public]: loop 2:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.public_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice moulin_mpc.ring.int192.I192) («at» : Array Std.Usize 4#usize)
  (i : Std.Usize) (c : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 2#usize) :
  Result (Array (Array Std.U64 4#usize) 2#usize)
  := do
  loop
    (fun (iter1, sums1) => inner.primes.public_loop0_loop0_loop0.body x «at» i
      c iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_samples::inner::primes::public]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.public_loop0_loop0.body
  (x : Slice moulin_mpc.ring.int192.I192) («at» : Array Std.Usize 4#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch)) (Slice inner.primes.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    inner.primes.apart
    let a := Array.repeat 4#usize 0#u64
    let sums := Array.repeat 2#usize a
    let sums1 ←
      inner.primes.public_loop0_loop0_loop0
        { start := 0#usize, «end» := 6#usize } x «at» i c sums
    let a1 ← inner.primes.PLAIN
    let a2 ← inner.primes.reduced sums1 a1
    let (b, index_mut_back) ← Slice.index_mut_usize out i
    let a3 ← Array.update b c a2
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::inner::primes::public]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.public_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice moulin_mpc.ring.int192.I192) («at» : Array Std.Usize 4#usize)
  (out : Slice inner.primes.Batch) (i : Std.Usize) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (iter1, out1) => inner.primes.public_loop0_loop0.body x «at» i iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::primes::public]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.public_loop0.body
  (x : Slice moulin_mpc.ring.int192.I192) («at» : Array Std.Usize 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch)) (Slice inner.primes.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      inner.primes.public_loop0_loop0
        { start := 0#usize, «end» := inner.BATCH } x «at» out i
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::inner::primes::public]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.public_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice moulin_mpc.ring.int192.I192) («at» : Array Std.Usize 4#usize)
  (out : Slice inner.primes.Batch) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (iter1, out1) => inner.primes.public_loop0.body x «at» iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::primes::public]: loop body 4:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.public_loop1_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch)) (Slice inner.primes.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    inner.primes.apart
    let b ← Slice.index_usize out i
    let a ← Array.index_usize b c
    let _ ← inner.primes.PLAIN
    let a1 ← inner.primes.PLAIN
    let f ← Array.index_usize a1 0#usize
    let a2 ← inner.primes.times a f
    let a3 ← inner.primes.less a2 1#u32
    let (b1, index_mut_back) ← Slice.index_mut_usize out i
    let a4 ← Array.update b1 c a3
    let s := index_mut_back a4
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::inner::primes::public]: loop 4:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.public_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice inner.primes.Batch)
  (i : Std.Usize) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (iter1, out1) => inner.primes.public_loop1_loop0.body i iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::primes::public]: loop body 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.public_loop1.body
  (iter : core.ops.range.Range Std.Usize) (out : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch)) (Slice inner.primes.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      inner.primes.public_loop1_loop0
        { start := 0#usize, «end» := inner.BATCH } out i
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::inner::primes::public]: loop 3:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.public_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice inner.primes.Batch) :
  Result (Slice inner.primes.Batch)
  := do
  loop
    (fun (iter1, out1) => inner.primes.public_loop1.body iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::primes::public]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.public
  (x : Slice moulin_mpc.ring.int192.I192) («at» : Array Std.Usize 4#usize)
  (out : Slice inner.primes.Batch) :
  Result (Slice inner.primes.Batch)
  := do
  let out1 ←
    inner.primes.public_loop0 { start := 0#usize, «end» := params.DEGREE } x
      «at» out
  let i ← params.DEGREE / 2#usize
  let out2 ← inner.primes.forward out1 i 1#usize
  inner.primes.public_loop1 { start := 0#usize, «end» := params.DEGREE } out2

/-- [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Totals}::clone]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Totals.Insts.CoreCloneClone.clone
  (self : inner.primes.Totals) : Result inner.primes.Totals := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::clone::Clone for glaze_lasting_samples::inner::primes::Totals}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Totals.Insts.CoreCloneClone : core.clone.Clone
  inner.primes.Totals := {
  clone := inner.primes.Totals.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::marker::Copy for glaze_lasting_samples::inner::primes::Totals}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Totals.Insts.CoreMarkerCopy : core.marker.Copy
  inner.primes.Totals := {
  cloneInst := inner.primes.Totals.Insts.CoreCloneClone
}

/-- [glaze_lasting_samples::inner::primes::{impl core::default::Default for glaze_lasting_samples::inner::primes::Totals}::default]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Totals.Insts.CoreDefaultDefault.default
  : Result inner.primes.Totals := do
  let a ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      2#usize (core.default.DefaultArray 4#usize core.default.DefaultU64))
  ok a

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl core::default::Default for glaze_lasting_samples::inner::primes::Totals}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Totals.Insts.CoreDefaultDefault : core.default.Default
  inner.primes.Totals := {
  default := inner.primes.Totals.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_lasting_samples::inner::primes::{impl zeroize::DefaultIsZeroes for glaze_lasting_samples::inner::primes::Totals}]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Totals.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  inner.primes.Totals := {
  coremarkerCopyInst := inner.primes.Totals.Insts.CoreMarkerCopy
  coredefaultDefaultInst := inner.primes.Totals.Insts.CoreDefaultDefault
}

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::add]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.Totals.add_loop0_loop0.body
  (x : Slice inner.primes.Pairs) (va : Slice (Array Std.U64 4#usize))
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : Array (Array (Array Std.U64 4#usize) 2#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 4#usize) 2#usize) 4#usize)) (Array (Array (Array Std.U64 4#usize)
    2#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let (a, index_mut_back) ← Array.index_mut_usize all c
    let p ← Slice.index_usize x u
    let a1 ← Array.index_usize p c
    let a2 ← Slice.index_usize va u
    let a3 ← inner.primes.add a a1 a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::add]: loop 1:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.Totals.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice inner.primes.Pairs)
  (va : Slice (Array Std.U64 4#usize))
  (all : Array (Array (Array Std.U64 4#usize) 2#usize) 4#usize) (u : Std.Usize)
  :
  Result (Array (Array (Array Std.U64 4#usize) 2#usize) 4#usize)
  := do
  loop
    (fun (iter1, all1) => inner.primes.Totals.add_loop0_loop0.body x va u iter1
      all1)
    (iter, all)

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::add]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.Totals.add_loop0.body
  (x : Slice inner.primes.Pairs) (va : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : Array (Array (Array Std.U64 4#usize) 2#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 4#usize) 2#usize) 4#usize)) (Array (Array (Array Std.U64 4#usize)
    2#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some u =>
    inner.primes.apart
    let all1 ←
      inner.primes.Totals.add_loop0_loop0
        { start := 0#usize, «end» := inner.BATCH } x va all u
    ok (cont (iter1, all1))

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::add]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.Totals.add_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice inner.primes.Pairs)
  (va : Slice (Array Std.U64 4#usize))
  (all : Array (Array (Array Std.U64 4#usize) 2#usize) 4#usize) :
  Result (Array (Array (Array Std.U64 4#usize) 2#usize) 4#usize)
  := do
  loop
    (fun (iter1, all1) => inner.primes.Totals.add_loop0.body x va iter1 all1)
    (iter, all)

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::add]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Totals.add
  (self : inner.primes.Totals) (x : Slice inner.primes.Pairs)
  (va : Slice (Array Std.U64 4#usize)) :
  Result inner.primes.Totals
  := do
  let i := Slice.len va
  let all ←
    inner.primes.Totals.add_loop0 { start := 0#usize, «end» := i } x va self
  ok all

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::take]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.Totals.take_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : inner.primes.Totals)
  (out : inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × inner.primes.Totals ×
    inner.primes.Batch) inner.primes.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    inner.primes.apart
    let a ← inner.primes.SCALED
    let a1 ← Array.index_usize self c
    let a2 ← inner.primes.reduced a1 a
    let a3 ← Array.update out c a2
    ok (cont (iter1, self, a3))

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::take]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.Totals.take_loop
  (iter : core.ops.range.Range Std.Usize) (self : inner.primes.Totals)
  (out : inner.primes.Batch) :
  Result inner.primes.Batch
  := do
  loop
    (fun (iter1, self1, out1) => inner.primes.Totals.take_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [glaze_lasting_samples::inner::primes::{glaze_lasting_samples::inner::primes::Totals}::take]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.Totals.take
  (self : inner.primes.Totals) :
  Result (inner.primes.Batch × inner.primes.Totals)
  := do
  let out ← inner.primes.Batch.Insts.CoreDefaultDefault.default
  let out1 ←
    inner.primes.Totals.take_loop { start := 0#usize, «end» := inner.BATCH }
      self out
  let self1 ← inner.primes.Totals.Insts.CoreDefaultDefault.default
  ok (out1, self1)

/-- [glaze_lasting_samples::inner::primes::joined]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.primes.joined_loop.body
  (y : Array Std.U32 8#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 4#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 2#usize)) (Array (Array Std.U64 4#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k =>
    inner.primes.apart
    let i ← Array.index_usize y k
    let i1 ← lift (UScalar.cast .U64 i)
    let a ← inner.primes.WEIGHTS
    let a1 ← Array.index_usize a k
    let s1 ← inner.primes.add_times s i1 a1
    ok (cont (iter1, s1))

/-- [glaze_lasting_samples::inner::primes::joined]: loop 0:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.primes.joined_loop
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.U32 8#usize)
  (s : Array (Array Std.U64 4#usize) 2#usize) :
  Result (Array (Array Std.U64 4#usize) 2#usize)
  := do
  loop
    (fun (iter1, s1) => inner.primes.joined_loop.body y iter1 s1)
    (iter, s)

/-- [glaze_lasting_samples::inner::primes::joined]:
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
def _root_.glaze_lasting_samples.inner.primes.joined
  (y : Array Std.U32 8#usize) : Result moulin_mpc.ring.int192.I192 := do
  let a := Array.repeat 4#usize 0#u64
  let s := Array.repeat 2#usize a
  let s1 ← inner.primes.joined_loop { start := 0#usize, «end» := 8#usize } y s
  let a1 ← Array.index_usize s1 0#usize
  let i ← Array.index_usize a1 3#usize
  let i1 ← 1#u64 <<< 57#i32
  let i2 ← lift (core.num.U64.wrapping_add i i1)
  let wraps ← i2 >>> 58#i32
  let a2 ← inner.primes.ALL
  let s2 ← inner.primes.add_times s1 wraps a2
  let a3 ← Array.index_usize s2 0#usize
  let i3 ← Array.index_usize a3 0#usize
  let a4 ← Array.index_usize s2 1#usize
  let i4 ← Array.index_usize a4 0#usize
  let a5 ← Array.index_usize s2 0#usize
  let i5 ← Array.index_usize a5 1#usize
  let a6 ← Array.index_usize s2 1#usize
  let i6 ← Array.index_usize a6 1#usize
  let a7 ← Array.index_usize s2 0#usize
  let i7 ← Array.index_usize a7 2#usize
  let a8 ← Array.index_usize s2 1#usize
  let i8 ← Array.index_usize a8 2#usize
  let i9 ←
    Array.index_usize (Array.make 6#usize [ i3, i4, i5, i6, i7, i8 ]) 0#usize
  let i10 ← lift (UScalar.cast .U128 i9)
  let i11 ←
    Array.index_usize (Array.make 6#usize [ i3, i4, i5, i6, i7, i8 ]) 1#usize
  let i12 ← lift (UScalar.cast .U128 i11)
  let i13 ← i12 <<< 30#i32
  let i14 ← lift (core.num.U128.wrapping_add i10 i13)
  let i15 ←
    Array.index_usize (Array.make 6#usize [ i3, i4, i5, i6, i7, i8 ]) 2#usize
  let i16 ← lift (UScalar.cast .U128 i15)
  let i17 ← i16 <<< 60#i32
  let low ← lift (core.num.U128.wrapping_add i14 i17)
  let i18 ←
    Array.index_usize (Array.make 6#usize [ i3, i4, i5, i6, i7, i8 ]) 3#usize
  let i19 ← lift (UScalar.cast .U128 i18)
  let i20 ←
    Array.index_usize (Array.make 6#usize [ i3, i4, i5, i6, i7, i8 ]) 4#usize
  let i21 ← lift (UScalar.cast .U128 i20)
  let i22 ← i21 <<< 30#i32
  let i23 ← lift (core.num.U128.wrapping_add i19 i22)
  let i24 ←
    Array.index_usize (Array.make 6#usize [ i3, i4, i5, i6, i7, i8 ]) 5#usize
  let i25 ← lift (UScalar.cast .U128 i24)
  let i26 ← i25 <<< 60#i32
  let high ← lift (core.num.U128.wrapping_add i23 i26)
  let i27 ← low >>> 90#i32
  let high1 ← lift (core.num.U128.wrapping_add high i27)
  let i28 ← lift (UScalar.cast .U64 low)
  let i29 ← low >>> 64#i32
  let i30 ← lift (UScalar.cast .U64 i29)
  let i31 ← 1#u64 <<< 26#i32
  let i32 ← i31 - 1#u64
  let i33 ← lift (i30 &&& i32)
  let i34 ← lift (UScalar.cast .U64 high1)
  let i35 ← i34 <<< 26#i32
  let i36 ← lift (i33 ||| i35)
  let i37 ← high1 >>> 38#i32
  let i38 ← lift (UScalar.cast .U64 i37)
  let i39 ← high1 >>> 54#i32
  let i40 ← lift (UScalar.cast .U64 i39)
  wide.reduce_long (Array.make 3#usize [ i28, i36, i38 ]) i40

end glaze_lasting_samples
