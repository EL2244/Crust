-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
import Rust.SeedEngineDraw.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::Entry]
    Source: 'seed-engine/src/check.rs' -/
structure check.Entry where
  left : program.Wire
  right : program.Wire
  group : Std.Usize
  weight : Std.Usize

/-- [seed_engine::check::Groups]
    Source: 'seed-engine/src/check.rs' -/
structure check.Groups (T : Type) where
  entries : alloc.vec.Vec check.Entry
  weights : alloc.vec.Vec T
  size : Std.Usize

/-- [seed_engine::check::bits::Sums]
    Source: 'seed-engine/src/check/bits.rs' -/
structure check.bits.Sums where
  rows : Array (Array k.K 64#usize) 4#usize
  turned : Array (Array k.K 64#usize) 4#usize

/-- [seed_engine::check::bits::Room]
    Source: 'seed-engine/src/check/bits.rs' -/
structure check.bits.Room where
  tables : Array (Array k.K 64#usize) 11#usize
  left : check.bits.Sums
  right : check.bits.Sums
  x : Array k.K 64#usize
  y : Array k.K 64#usize

/-- [seed_engine::check::bits::Factors]
    Source: 'seed-engine/src/check/bits.rs' -/
structure check.bits.Factors where
  list : Array k.K 64#usize
  picks : Array k.K 64#usize

/-- Trait declaration: [seed_engine::check::Whole]
    Source: 'seed-engine/src/check.rs' -/
structure check.Whole (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  plus : Self → Self → Result Self
  minus : Self → Self → Result Self
  times : Self → Self → Result Self
  draw_many : mldsa.keccak.Stream → Std.Usize → alloc.vec.Vec Self → Result
    (mldsa.keccak.Stream × (alloc.vec.Vec Self))
  node : Std.Usize → Result Self
  is_node : Self → Result Bool
  basis : Std.Usize → Self → Result (alloc.vec.Vec Self)
  dot : Slice Self → Slice Self → Result Self
  of : store.Data → Result (Slice Self)
  wrap : alloc.vec.Vec Self → Result store.Data
  mix : Slice Self → Slice Self → Std.Usize → Std.Usize → Result (Slice Self)

/-- Trait declaration: [seed_engine::check::Big]
    Source: 'seed-engine/src/check.rs' -/
structure check.Big (Self : Type) where
  PACK : Result Std.Usize
  WholeInst : check.Whole Self
  rows : program.Plan → store.Store → program.Line → Slice Self → Bool → Result
    Self
  joined : program.Plan → store.Store → program.Line → Slice Self →
    alloc.vec.Vec Self → alloc.vec.Vec Self → Result (Self × (alloc.vec.Vec
    Self) × (alloc.vec.Vec Self))
  star : store.Store → program.Line → Slice Self → alloc.vec.Vec Self →
    alloc.vec.Vec Self → Result ((alloc.vec.Vec Self) × (alloc.vec.Vec Self))
  lower : Slice Self → program.Ring → program.Ring → Result (Slice Self)
  starred : program.Plan → store.Store → program.Line → Slice Self →
    alloc.vec.Vec Self → alloc.vec.Vec Self → Result ((alloc.vec.Vec Self) ×
    (alloc.vec.Vec Self))
  pairs : Slice Self → Slice Self → Std.Usize → Std.Usize → Slice Self → Result
    (Slice Self)
  cross : program.Plan → store.Store → check.Groups Self → Result
    (alloc.vec.Vec Self)
  fold : program.Plan → store.Store → check.Groups Self → Slice Self → Slice
    Self → alloc.vec.Vec Self → alloc.vec.Vec Self → Result ((alloc.vec.Vec
    Self) × (alloc.vec.Vec Self))
  second : program.Plan → store.Store → check.Groups Self → Slice Self → Slice
    Self → Result (Slice Self)

/-- [seed_engine::check::dots::Side]
    Source: 'seed-engine/src/check/dots.rs' -/
structure check.dots.Side where
  m : Std.Usize
  view : program.View
  outer : Std.Usize

/-- [seed_engine::check::Side]
    Source: 'seed-engine/src/check.rs' -/
structure check.Side (T : Type) where
  groups : check.Groups T
  first : alloc.vec.Vec T
  x : alloc.vec.Vec T
  y : alloc.vec.Vec T
  z : T
  others : alloc.vec.Vec T

/-- [seed_engine::check::ring::Side]
    Source: 'seed-engine/src/check/ring.rs' -/
structure check.ring.Side (W : Type) where
  n : Std.Usize
  e : small.Small
  powers : alloc.vec.Vec (Array W 256#usize)
  weights : alloc.vec.Vec (Array W 256#usize)
  entries : alloc.vec.Vec check.Entry
  x : alloc.vec.Vec (Array W 256#usize)
  y : alloc.vec.Vec (Array W 256#usize)
  z : Array W 256#usize
  others : alloc.vec.Vec (Array W 256#usize)

/-- [seed_engine::check::ring::Sums]
    Source: 'seed-engine/src/check/ring.rs' -/
structure check.ring.Sums (W : Type) where
  long : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)
  short : alloc.vec.Vec (Array W 512#usize)
  waiting : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)
  full : Std.Usize

/-- [seed_engine::check::One]
    Source: 'seed-engine/src/check.rs' -/
@[discriminant isize]
inductive check.One where
| K : check.Side k.K → check.One
| F : check.Side fq.F → check.One
| Narrow : check.ring.Side Std.U32 → check.One
| Wide : check.ring.Side Std.U64 → check.One

/-- [seed_engine::check::Either]
    Source: 'seed-engine/src/check.rs' -/
@[discriminant isize]
inductive check.Either where
| K : check.Side k.K → check.Either
| F : check.Side fq.F → check.Either
| Narrow : check.ring.Side Std.U32 → check.Either
| Wide : check.ring.Side Std.U64 → check.Either
| Six : check.Side prime.Six → check.Either
| P : check.Side fp.P → check.Either
| Large : check.Side large.Six → check.Either
| BySlot : alloc.vec.Vec check.One → check.Either

/-- [seed_engine::check::Claim]
    Source: 'seed-engine/src/check.rs' -/
@[reducible]
def _root_.seed_engine.check.Claim := check.Either

end seed_engine
