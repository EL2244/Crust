-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Hash
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::firm::claims::holders]:
    Source: 'seed-engine/src/firm/claims.rs' -/
def _root_.seed_engine.firm.claims.holders
  (kems : Array Std.U8 64#usize) (claims : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice kems)
  let s1 ← lift (Array.to_slice claims)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hash.digest (Rust.toStr "seed-engine/firm-holders") s2

end seed_engine
