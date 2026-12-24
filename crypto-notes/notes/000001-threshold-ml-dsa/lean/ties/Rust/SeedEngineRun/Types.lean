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
import Rust.SeedEngineSlots.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::trace::Replay]
    Source: 'seed-engine/src/check/trace.rs' -/
structure check.trace.Replay where
  first : store.Data
  x : store.Data
  y : store.Data
  levels : alloc.vec.Vec store.Data
  rows : store.Data
  terms : store.Data

/-- [seed_engine::firm::dispute::sums::Block]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
structure firm.dispute.sums.Block (T : Type) where
  wire : program.Wire
  first : Std.Usize
  count : Std.Usize
  scale : T
  one : Option Std.Usize
  two : Option Std.Usize

/-- [seed_engine::firm::dispute::sums::Sum]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
structure firm.dispute.sums.Sum (T : Type) where
  blocks : alloc.vec.Vec (firm.dispute.sums.Block T)
  starts : alloc.vec.Vec Std.Usize
  table : alloc.vec.Vec T
  carried : alloc.vec.Vec (Std.Usize × T)
  constant : T

/-- [seed_engine::firm::dispute::rows::Rows]
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
structure firm.dispute.rows.Rows (T : Type) where
  lines : alloc.vec.Vec Std.Usize
  starts : alloc.vec.Vec Std.Usize
  weights : alloc.vec.Vec T
  before : alloc.vec.Vec Std.Usize

/-- [seed_engine::firm::dispute::asks::Public]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
structure firm.dispute.asks.Public (T : Type) where
  test : Std.Usize
  rows : firm.dispute.rows.Rows T
  near : alloc.vec.Vec (alloc.vec.Vec T)
  far : alloc.vec.Vec (alloc.vec.Vec T)
  last : Option ((Array Std.Usize 3#usize) × (firm.dispute.sums.Sum T))

/-- [seed_engine::link::trace::Trace]
    Source: 'seed-engine/src/link/trace.rs' -/
structure link.trace.Trace where
  state : link.State
  powers : link.Powers

/-- [seed_engine::firm::dispute::sums::Cache]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
structure firm.dispute.sums.Cache where
  shown : alloc.vec.Vec (Option (program.Wire × program.Public))
  masks : alloc.vec.Vec (Option (program.Wire × program.Public))
  places : alloc.vec.Vec (Option Std.Usize)
  lines : alloc.vec.Vec (Option Std.Usize)
  trace : Option link.trace.Trace

/-- [seed_engine::run::after::Active]
    Source: 'seed-engine/src/run/after.rs' -/
structure run.after.Active where
  check : Std.Usize
  ring : Std.Usize
  claim : seed_engine.check.Claim

/-- [seed_engine::run::Stage]
    Source: 'seed-engine/src/run.rs' -/
@[discriminant isize]
inductive run.Stage where
| Joined : run.Stage
| Ready : run.Stage
| Prepared : run.Stage
| Sent : run.Stage
| Verdict : run.Stage
| Passed : run.Stage
| Stopped : run.Stage

/-- [seed_engine::run::firm::Pending]
    Source: 'seed-engine/src/run/firm.rs' -/
structure run.firm.Pending where
  «name» : Array Std.U8 64#usize
  view : Array Std.U8 64#usize
  entry : alloc.vec.Vec Std.U8
  root : Option (Array Std.U8 64#usize)
  revealed : Bool

/-- [seed_engine::run::firm::Phase]
    Source: 'seed-engine/src/run/firm.rs' -/
@[discriminant isize]
inductive run.firm.Phase where
| Joining : run.firm.Phase
| Apart : run.firm.Phase
| Working : run.firm.Phase
| Closed : run.firm.Phase
| Locked : run.firm.Phase
| Ready : run.firm.Phase
| Dead : run.firm.Phase
| Stopped : run.firm.Phase

/-- [seed_engine::run::firm::State]
    Source: 'seed-engine/src/run/firm.rs' -/
structure run.firm.State where
  crew : Option firm.crew.Crew
  phase : run.firm.Phase
  views : alloc.vec.Vec (Array Std.U8 64#usize)
  sent : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  passed : alloc.vec.Vec Bool
  coins : Array (Array Std.U8 32#usize) 2#usize
  pending : Option run.firm.Pending
  spreads : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)
  appended : alloc.vec.Vec Std.U8

/-- [seed_engine::run::dead::Work]
    Source: 'seed-engine/src/run/dead.rs' -/
structure run.dead.Work (T : Type) where
  known : firm.dispute.asks.Public T
  replay : check.trace.Replay
  gap : store.Data
  word : T

/-- [seed_engine::run::dead::Dead]
    Source: 'seed-engine/src/run/dead.rs' -/
structure run.dead.Dead where
  asked : Std.Usize
  cache : firm.dispute.sums.Cache
  k : Option (run.dead.Work seed_engine.k.K)
  f : Option (run.dead.Work fq.F)
  p : Option (run.dead.Work fp.P)
  l : Option (run.dead.Work lam.Lam)

/-- [seed_engine::run::Run]
    Source: 'seed-engine/src/run.rs' -/
structure run.Run where
  plan : program.Plan
  me : Std.Usize
  setup : Array Std.U8 64#usize
  small : seed_engine.small.Small
  rid : Array Std.U8 64#usize
  g : Array Std.U8 64#usize
  stage : run.Stage
  done : Std.Usize
  store : seed_engine.store.Store
  link : Option seed_engine.link.State
  claims : alloc.vec.Vec check.Claim
  coins : Option mldsa.keccak.Stream
  kept : alloc.vec.Vec Std.U8
  lists : alloc.vec.Vec Std.U8
  waiting : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  dropped : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  given : alloc.vec.Vec Std.Usize
  panels : alloc.vec.Vec terms.Weight
  z : alloc.vec.Vec lam.Lam
  names : alloc.vec.Vec (Array Std.U8 64#usize)
  active : alloc.vec.Vec run.after.Active
  without : Std.U64
  firm : Option run.firm.State
  dead : Option run.dead.Dead
  print : Option (zeroize.Zeroizing (Array Std.U8 64#usize))
  sum : zeroize.Zeroizing (Array Std.U8 32#usize)

/-- [seed_engine::run::Mine]
    Source: 'seed-engine/src/run.rs' -/
structure run.Mine where
  places : alloc.vec.Vec Std.Usize
  parts : alloc.vec.Vec terms.Part
  others : Std.U32
  room : Std.Usize

end seed_engine
