-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::bundle::Field]
    Source: 'seed-engine/src/bundle.rs' -/
structure bundle.Field where
  short : Bool

/-- [seed_engine::bundle::Slots]
    Source: 'seed-engine/src/bundle.rs' -/
structure bundle.Slots where
  bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  residues : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  short : alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- [seed_engine::relay::firm::Desk]
    Source: 'seed-engine/src/relay/firm.rs' -/
structure relay.firm.Desk where
  views : alloc.vec.Vec (Array Std.U8 64#usize)
  log : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  commits : alloc.vec.Vec (Array Std.U8 64#usize)
  passed : Option Bool
  appended : alloc.vec.Vec Std.U8

/-- [seed_engine::relay::Relay]
    Source: 'seed-engine/src/relay.rs' -/
structure relay.Relay where
  plan : program.Plan
  targets : alloc.vec.Vec Std.Usize
  g : Array Std.U8 64#usize
  next : Std.Usize
  publics : alloc.vec.Vec store.Data
  desk : relay.firm.Desk
  bare : Bool

/-- [seed_engine::relay::Sum]
    Source: 'seed-engine/src/relay.rs' -/
structure relay.Sum where
  bytes : alloc.vec.Vec Std.U8
  values : alloc.vec.Vec Std.U32
  wide : alloc.vec.Vec Std.U64

/-- [seed_engine::relay::Round]
    Source: 'seed-engine/src/relay.rs' -/
structure relay.Round where
  «at» : alloc.vec.Vec Std.Usize
  chain : mldsa.keccak.Xof
  opened : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  parts : alloc.vec.Vec mldsa.keccak.Xof

end seed_engine
