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

/-- [seed_engine::link::preimage]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.preimage (x : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← lift (core.num.U64.wrapping_mul i 8396809#u64)
  let i2 ← i1 >>> 33#i32
  let i3 ← lift (UScalar.cast .U32 i2)
  let b ← lift (core.num.U32.wrapping_add x i3)
  let i4 ← b >>> 23#i32
  ok (core.num.U32.wrapping_sub b i4)

/-- [seed_engine::link::gamma_weight]:
    Source: 'seed-engine/src/link.rs' -/
def _root_.seed_engine.link.gamma_weight (i : Std.Usize) : Result Std.U32 := do
  if i < 10#usize
  then 1#u32 <<< i
  else let i1 ← i - 10#usize
       1023#u32 <<< i1

end seed_engine
