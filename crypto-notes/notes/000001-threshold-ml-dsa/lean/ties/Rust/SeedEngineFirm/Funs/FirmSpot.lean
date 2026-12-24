-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::spot::ENDS]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.spot.ENDS : Result (Array Std.Usize 4#usize) := do
  let i ← 1#usize <<< 26#i32
  let i1 ← 1#usize <<< 22#i32
  let i2 ← 1#usize <<< 22#i32
  let i3 ← 1#usize <<< 22#i32
  ok (Array.make 4#usize [ i, i1, i2, i3 ])

end seed_engine
