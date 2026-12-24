-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
import Rust.SeedEngineDraw.Funs
import Rust.SeedEngineFirm.Funs
import Rust.SeedEngineCheck.Funs
import Rust.SeedEngineLink.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait declaration: [seed_engine::check::slots::Weighed]
    Source: 'seed-engine/src/check/slots.rs' -/
structure check.slots.Weighed (Self : Type) where
  BigInst : check.Big Self
  weight : keys.Terms → Std.U32 → Std.Usize → Std.Usize → Result Self

/-- [seed_engine::check::slots::Sides]
    Source: 'seed-engine/src/check/slots.rs' -/
@[discriminant isize]
inductive check.slots.Sides where
| K : alloc.vec.Vec (check.Side k.K) → check.slots.Sides
| F : alloc.vec.Vec (check.Side fq.F) → check.slots.Sides
| P : alloc.vec.Vec (check.Side fp.P) → check.slots.Sides
| L : alloc.vec.Vec (check.Side lam.Lam) → check.slots.Sides

/-- [seed_engine::check::slots::Spread]
    Source: 'seed-engine/src/check/slots.rs' -/
@[reducible]
def _root_.seed_engine.check.slots.Spread := check.slots.Sides

end seed_engine
