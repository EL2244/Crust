-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRelay.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::relay::firm::{impl core::default::Default for seed_engine::relay::firm::Desk}::default]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Desk.Insts.CoreDefaultDefault.default
  : Result relay.firm.Desk := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Array Std.U8 64#usize)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec
      (alloc.vec.Vec Std.U8))
  let v2 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Array Std.U8 64#usize)
  let o ← core.option.Option.Insts.CoreDefaultDefault.default Bool
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  ok { views := v, log := v1, commits := v2, passed := o, appended := v3 }

end seed_engine
