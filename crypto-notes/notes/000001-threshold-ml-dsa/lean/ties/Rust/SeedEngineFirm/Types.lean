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

/-- [seed_engine::firm::crew::Crew]
    Source: 'seed-engine/src/firm/crew.rs' -/
structure firm.crew.Crew where
  preparers : Std.U32
  kid : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  me : Std.Usize
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  sets : alloc.vec.Vec Std.U32
  covers : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [seed_engine::firm::pads::Pass]
    Source: 'seed-engine/src/firm/pads.rs' -/
structure firm.pads.Pass where
  start : Array Std.U64 25#usize
  states : lanes.States
  key : Array Std.U8 136#usize
  block : Array Std.U8 136#usize

/-- [seed_engine::firm::pads::Label]
    Source: 'seed-engine/src/firm/pads.rs' -/
structure firm.pads.Label where
  setup : Array Std.U8 64#usize
  round : Std.Usize
  view : Array Std.U8 64#usize
  «class» : firm.pads.Class

/-- [seed_engine::firm::crew::Pieces]
    Source: 'seed-engine/src/firm/crew.rs' -/
structure firm.crew.Pieces where
  start : Array Std.U64 25#usize
  keyed : lanes.States
  states : lanes.States
  block : Array Std.U8 136#usize

/-- [seed_engine::firm::crew::Wanted]
    Source: 'seed-engine/src/firm/crew.rs' -/
structure firm.crew.Wanted where
  holds : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  met : alloc.vec.Vec Std.U64
  into : alloc.vec.Vec Std.Usize

/-- [seed_engine::firm::sweep::Units]
    Source: 'seed-engine/src/firm/sweep.rs' -/
def _root_.seed_engine.firm.sweep.Units :=
  Std.U8 × Std.U32 × Std.U32 × Array Std.U64 8#usize × Std.U64

/-- [seed_engine::firm::sweep::Table]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Table where
  half : Std.Usize
  low : alloc.vec.Vec (Std.U8 × Std.U32 × Std.U32)
  high : alloc.vec.Vec (Std.U8 × Std.U32 × Std.U32)
  factors : alloc.vec.Vec firm.sweep.Units

/-- [seed_engine::firm::sweep::Logs]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Logs where
  order : Std.Usize
  log : Array Std.U8 256#usize
  exp : Array Std.U8 256#usize

/-- [seed_engine::firm::sweep::Broad]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Broad where
  half : Std.Usize
  low : alloc.vec.Vec ((Array Std.U64 8#usize) × Std.U64)
  high : alloc.vec.Vec ((Array Std.U64 8#usize) × Std.U64)

/-- [seed_engine::firm::sweep::Job]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Job where
  «class» : Std.Usize
  family : program.Family
  table : Std.Usize
  «at» : Std.Usize
  lens : alloc.vec.Vec Std.Usize
  step : firm.sweep.Units
  own : Bool

/-- [seed_engine::firm::sweep::Fill]
    Source: 'seed-engine/src/firm/sweep.rs' -/
@[reducible]
def _root_.seed_engine.firm.sweep.Fill :=
  zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 16#usize))

/-- [seed_engine::firm::sweep::Range]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Range where
  first : Std.Usize
  count : Std.Usize
  jobs : alloc.vec.Vec Std.Usize
  before : Std.Usize

/-- [seed_engine::firm::sweep::Sums]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Sums where
  len : Std.Usize
  by_weight : Std.Usize
  words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  short : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  plain : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  big : zeroize.Zeroizing (alloc.vec.Vec Std.U128)

/-- [seed_engine::firm::sweep::Read]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Read where
  x : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  count : Std.Usize

/-- [seed_engine::firm::sweep::Waiting]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Waiting where
  refused : Array (Std.Usize × Std.Usize) 16#usize
  count : Std.Usize

/-- [seed_engine::firm::sweep::Source]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Source where
  first : Std.Usize
  short : Bool
  long : keys.Long

/-- [seed_engine::firm::sweep::Drawn]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Drawn where
  len : Std.Usize
  words : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) 2#usize
  values : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) 2#usize

/-- [seed_engine::firm::sweep::Layout]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Layout where
  by_t : alloc.vec.Vec (alloc.vec.Vec firm.sweep.Range)
  numbers : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 16#usize))
  room : Std.Usize
  all : Std.Usize

/-- [seed_engine::firm::sweep::Course]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Course where
  e : small.Small
  logs : firm.sweep.Logs
  long : keys.Long
  meets : Std.U32
  once : Bool
  broad : alloc.vec.Vec firm.sweep.Broad
  layout : firm.sweep.Layout

/-- [seed_engine::firm::sweep::Work]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Work where
  sums : alloc.vec.Vec firm.sweep.Sums
  reader : long.Reader
  bytes : firm.sweep.Fill
  residues : firm.sweep.Read
  x : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  weights : alloc.vec.Vec (Std.Usize × Std.U32 × Std.U32)
  far : alloc.vec.Vec ((Array Std.U64 8#usize) × Std.U64)
  last : (Std.Usize × Std.Usize × Std.Usize)

/-- [seed_engine::firm::sweep::Visit]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Visit where
  i : Std.Usize
  t : Std.Usize
  first : Std.Usize
  skip : Std.Usize

/-- [seed_engine::firm::sweep::Derived]
    Source: 'seed-engine/src/firm/sweep.rs' -/
structure firm.sweep.Derived where
  start : Array Std.U64 25#usize
  states : lanes.States
  kappa : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize)

/-- [seed_engine::firm::tally::Birth]
    Source: 'seed-engine/src/firm/tally.rs' -/
structure firm.tally.Birth where
  kid : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  preparers : Std.U32
  body : alloc.vec.Vec Std.U8
  held : Array Std.U8 64#usize
  salts : Array Std.U8 64#usize

/-- [seed_engine::firm::tally::Sums]
    Source: 'seed-engine/src/firm/tally.rs' -/
structure firm.tally.Sums where
  k : seed_engine.k.K
  f : fq.F
  p : fp.P
  l : lam.Lam

/-- [seed_engine::firm::words::Swept]
    Source: 'seed-engine/src/firm/words.rs' -/
structure firm.words.Swept where
  drawn : alloc.vec.Vec firm.sweep.Drawn
  first : Array Std.Usize 4#usize
  «at» : alloc.vec.Vec Std.Usize

/-- [seed_engine::firm::words::Rows]
    Source: 'seed-engine/src/firm/words.rs' -/
structure firm.words.Rows where
  lens : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  «at» : alloc.vec.Vec Std.Usize
  used : Array Bool 4#usize

/-- [seed_engine::firm::Fault]
    Source: 'seed-engine/src/firm.rs' -/
@[discriminant isize]
inductive firm.Fault where
| Named : Std.U32 → firm.Fault
| Late : Std.U32 → firm.Fault
| Order : firm.Fault

end seed_engine
