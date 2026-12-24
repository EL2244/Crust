-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
import Rust.SeedEngineDraw.Funs
import Rust.SeedEngineCheck.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::link::Powers]
    Source: 'seed-engine/src/link.rs' -/
structure link.Powers where
  g : Array Std.U8 64#usize
  inverses : alloc.vec.Vec (alloc.vec.Vec k.K)
  tables : alloc.vec.Vec link.powers.Tables
  fixed : alloc.vec.Vec (Array (alloc.vec.Vec (Array k.K 64#usize)) 2#usize)
  bases : alloc.vec.Vec (alloc.vec.Vec (Array k.K 64#usize))
  dealer : Std.Usize

/-- [seed_engine::link::State]
    Source: 'seed-engine/src/link.rs' -/
structure link.State where
  weights : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  factors : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  without : Std.U64
  powers : Option link.Powers

/-- [seed_engine::link::Held]
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.Held := alloc.vec.Vec Std.U8

/-- [seed_engine::link::Weights]
    Source: 'seed-engine/src/link.rs' -/
structure link.Weights where
  reader : long.Reader
  key : Array Std.U8 64#usize
  next : Std.Usize
  held : link.Held
  «at» : Std.Usize

/-- [seed_engine::link::Low]
    Source: 'seed-engine/src/link.rs' -/
@[reducible]
def _root_.seed_engine.link.Low := Array (Array Std.U64 64#usize) 4#usize

/-- [seed_engine::link::Last]
    Source: 'seed-engine/src/link.rs' -/
structure link.Last where
  low : alloc.vec.Vec link.Low
  middle : alloc.vec.Vec k.K
  high : alloc.vec.Vec k.K
  sum : alloc.vec.Vec k.Wide

end seed_engine
