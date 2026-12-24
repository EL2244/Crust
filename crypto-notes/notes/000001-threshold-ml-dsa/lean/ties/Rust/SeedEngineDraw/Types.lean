-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait declaration: [seed_engine::draw::kernels::Number]
    Source: 'seed-engine/src/draw/kernels.rs' -/
structure draw.kernels.Number (Self : Type) where
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  cut : Std.U64 → Result Self
  wide : Self → Result Std.U64
  times_plus : Self → Self → Self → Result Self

/-- [seed_engine::draw::kernels::Cell]
    Source: 'seed-engine/src/draw/kernels.rs' -/
structure draw.kernels.Cell where
  all : Array Std.U64 16#usize
  high : Array Std.U16 16#usize
  low : Array Std.U16 16#usize

/-- [seed_engine::draw::kernels::Total]
    Source: 'seed-engine/src/draw/kernels.rs' -/
structure draw.kernels.Total where
  all : Array Std.U64 16#usize
  high : Array Std.U16 16#usize

/-- [seed_engine::draw::kernels::Factor]
    Source: 'seed-engine/src/draw/kernels.rs' -/
structure draw.kernels.Factor where
  half : Array Std.U64 4#usize
  high : Array Std.U16 16#usize
  low : Array Std.U16 16#usize

/-- [seed_engine::draw::large::Strings]
    Source: 'seed-engine/src/draw/large.rs' -/
@[reducible]
def _root_.seed_engine.draw.large.Strings := zeroize.Zeroizing (alloc.vec.Vec Std.U64)

/-- [seed_engine::draw::Part]
    Source: 'seed-engine/src/draw.rs' -/
structure draw.Part (T : Type) where
  wire : Std.Usize
  «at» : Std.Usize
  len : Std.Usize
  points : alloc.vec.Vec T
  values : alloc.vec.Vec T

/-- [seed_engine::draw::numbers::Weights]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Weights where
  points : Std.Usize
  half : Std.Usize
  low : alloc.vec.Vec (Array Std.U64 8#usize)
  high : alloc.vec.Vec (Array Std.U64 8#usize)
  last : Std.Usize
  columns : Array (Array Std.U64 8#usize) 8#usize

/-- [seed_engine::draw::numbers::Primes]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Primes where
  half : Std.Usize
  low : alloc.vec.Vec Std.U64
  high : alloc.vec.Vec Std.U64
  residues : Array (alloc.vec.Vec Std.U32) 2#usize

/-- [seed_engine::draw::numbers::Rows]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Rows (T : Type) where
  all : alloc.vec.Vec T
  first : Std.Usize
  size : Std.Usize

/-- [seed_engine::draw::numbers::Narrow]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Narrow (T : Type) where
  unit : program.Unit
  room : Std.Usize
  x : draw.numbers.Rows T
  sums : alloc.vec.Vec T
  halves : alloc.vec.Vec Std.U64
  both : alloc.vec.Vec Std.U128
  low : alloc.vec.Vec Std.U32
  run : alloc.vec.Vec Std.U64

/-- [seed_engine::draw::numbers::Seeds]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Seeds where
  held : alloc.vec.Vec Std.Usize
  primes : draw.numbers.Primes
  first : Std.Usize

/-- [seed_engine::draw::numbers::Wires]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Wires where
  rings : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64))
  primes : alloc.vec.Vec (draw.Part Std.U64)
  residues : alloc.vec.Vec (draw.Part Std.U32)
  next : alloc.vec.Vec Std.Usize

/-- [seed_engine::draw::numbers::Wide]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Wide where
  unit : program.Unit
  room : Std.Usize
  own : Bool
  x : draw.numbers.Rows Std.U64
  split : alloc.vec.Vec (Array draw.kernels.Cell 8#usize)
  sums : alloc.vec.Vec draw.kernels.Total
  totals : alloc.vec.Vec Std.U128
  ups : alloc.vec.Vec Std.U64
  run : alloc.vec.Vec Std.U64

/-- [seed_engine::draw::numbers::Task]
    Source: 'seed-engine/src/draw/numbers.rs' -/
structure draw.numbers.Task where
  seeds : draw.numbers.Seeds
  weights : alloc.vec.Vec draw.numbers.Weights
  wires : draw.numbers.Wires

/-- [seed_engine::draw::short::Sums]
    Source: 'seed-engine/src/draw/short.rs' -/
structure draw.short.Sums where
  narrow : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  wide : zeroize.Zeroizing (alloc.vec.Vec Std.U128)
  own : Bool

/-- [seed_engine::draw::short::Held]
    Source: 'seed-engine/src/draw/short.rs' -/
@[reducible]
def _root_.seed_engine.draw.short.Held := zeroize.Zeroizing (alloc.vec.Vec Std.U64)

/-- [seed_engine::draw::short::Weights]
    Source: 'seed-engine/src/draw/short.rs' -/
structure draw.short.Weights where
  half : Std.Usize
  product : alloc.vec.Vec (Array Std.U8 256#usize)
  low : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  high : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  first : alloc.vec.Vec Std.U32
  second : alloc.vec.Vec Std.U32

/-- [seed_engine::draw::tens::Sums]
    Source: 'seed-engine/src/draw/tens.rs' -/
structure draw.tens.Sums where
  both : alloc.vec.Vec Std.U32
  third : alloc.vec.Vec Std.U32
  refused : alloc.vec.Vec Std.Usize

/-- [seed_engine::draw::Held]
    Source: 'seed-engine/src/draw.rs' -/
structure draw.Held where
  «at» : Std.Usize
  set : Std.U32
  small : Std.U8
  residue : Std.U32
  short : Std.U32

/-- [seed_engine::draw::Room]
    Source: 'seed-engine/src/draw.rs' -/
structure draw.Room where
  words : alloc.vec.Vec Std.U64
  first : Std.Usize

/-- [seed_engine::draw::Sum]
    Source: 'seed-engine/src/draw.rs' -/
@[reducible]
def _root_.seed_engine.draw.Sum := draw.Room

/-- [seed_engine::draw::Pair]
    Source: 'seed-engine/src/draw.rs' -/
structure draw.Pair where
  low : draw.Room
  high : draw.Room

/-- [seed_engine::draw::Sums]
    Source: 'seed-engine/src/draw.rs' -/
structure draw.Sums (OWN : Bool) where
  weighed : draw.Pair
  plain : draw.Pair
  weight : Std.U32
  refused : alloc.vec.Vec Std.Usize

/-- [seed_engine::draw::Outside]
    Source: 'seed-engine/src/draw.rs' -/
structure draw.Outside where
  store : seed_engine.store.Store

end seed_engine
