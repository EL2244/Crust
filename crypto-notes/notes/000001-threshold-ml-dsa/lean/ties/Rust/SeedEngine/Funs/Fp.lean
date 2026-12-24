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

/-- [seed_engine::fp::MOD]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.fp.MOD : Std.U32 := 1021#u32

/-- [seed_engine::fp::once]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.once (x : Std.U32) : Result Std.U32 := do
  let y ← lift (core.num.U32.wrapping_sub x fp.MOD)
  let i ← y >>> 31#i32
  let i1 ← core.num.U32.wrapping_neg i
  let i2 ← lift (fp.MOD &&& i1)
  ok (core.num.U32.wrapping_add y i2)

/-- [seed_engine::fp::add]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.add (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_add a b)
  fp.once i

/-- [seed_engine::fp::sub]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.sub (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_add a fp.MOD)
  let i1 ← lift (core.num.U32.wrapping_sub i b)
  fp.once i1

end seed_engine
