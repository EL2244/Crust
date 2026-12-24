-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::prime::P]
    Source: 'seed-engine/src/prime.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.prime.P : Result Std.U64 := do
  let i ← 1#u64 <<< 17#i32
  let i1 ← 330#u64 * i
  let i2 ← i1 * 8380417#u64
  i2 + 1#u64

/-- [seed_engine::prime::ROOM]
    Source: 'seed-engine/src/prime.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.prime.ROOM : Result Std.U64 := do
  let i ← prime.P
  let i1 ← core.num.U64.MAX / i
  let i2 ← prime.P
  i1 * i2

/-- [seed_engine::prime::fits]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.fits (x : Std.U64) : Result Bool := do
  let i ← prime.ROOM
  ct.open core.core.marker.CopyBool (x < i)

/-- [seed_engine::prime::once]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.once (x : Std.U64) : Result Std.U64 := do
  let i ← prime.P
  let y ← lift (core.num.U64.wrapping_sub x i)
  let i1 ← y >>> 63#i32
  let i2 ← core.num.U64.wrapping_neg i1
  let i3 ← prime.P
  let i4 ← lift (i3 &&& i2)
  ok (core.num.U64.wrapping_add y i4)

/-- [seed_engine::prime::sub]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.sub (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← prime.P
  let i1 ← lift (core.num.U64.wrapping_add a i)
  let i2 ← lift (core.num.U64.wrapping_sub i1 b)
  prime.once i2

/-- [seed_engine::prime::add]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.add (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_add a b)
  prime.once i

/-- [seed_engine::prime::OVER]
    Source: 'seed-engine/src/prime.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.prime.OVER : Result Std.U128 := do
  let i ← 1#u128 <<< 112#i32
  let i1 ← prime.P
  let i2 ← lift (UScalar.cast .U128 i1)
  i / i2

/-- [seed_engine::prime::reduce]:
    Source: 'seed-engine/src/prime.rs' -/
def _root_.seed_engine.prime.reduce (x : Std.U128) : Result Std.U64 := do
  let i ← x >>> 47#i32
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← prime.OVER
  let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
  let i5 ← i4 >>> 65#i32
  let guess ← lift (UScalar.cast .U64 i5)
  let i6 ← lift (UScalar.cast .U64 x)
  let i7 ← prime.P
  let i8 ← lift (core.num.U64.wrapping_mul guess i7)
  let i9 ← lift (core.num.U64.wrapping_sub i6 i8)
  let i10 ← prime.once i9
  prime.once i10

end seed_engine
