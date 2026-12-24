-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::lam::eight::Lanes]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.Lanes (W : Type) := Array W 8#usize

/-- Trait declaration: [seed_engine::lam::Word]
    Source: 'seed-engine/src/lam.rs' -/
structure lam.Word (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  coredefaultDefaultInst : core.default.Default Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  of : Std.U64 → Result Self
  wide : Self → Result Std.U64
  add : Self → Self → Result Self
  sub : Self → Self → Result Self
  mul : Self → Self → Result Self

/-- [seed_engine::lam::eight::Room]
    Source: 'seed-engine/src/lam/eight.rs' -/
structure lam.eight.Room (W : Type) where
  out : alloc.vec.Vec (lam.eight.Lanes W)
  room : alloc.vec.Vec (lam.eight.Lanes W)

/-- [seed_engine::lam::Spread]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Spread (W : Type) := Array W 1088#usize

/-- [seed_engine::lam::Sum]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Sum (W : Type) := Array (Array W 64#usize) 27#usize

/-- [seed_engine::lam::Lam]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam := Array Std.U64 256#usize

/-- [seed_engine::prime::Six]
    Source: 'seed-engine/src/prime.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six := Array Std.U64 6#usize

end seed_engine
