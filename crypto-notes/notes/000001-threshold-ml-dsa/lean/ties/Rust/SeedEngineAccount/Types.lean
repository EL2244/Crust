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
import Rust.SeedEngineSpot.Funs
import Rust.SeedEngineCheck.Funs
import Rust.SeedEngineLink.Funs
import Rust.SeedEngineSlots.Funs
import Rust.SeedEngineRun.Funs
import Rust.SeedEngineProgram.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::prove::Rows]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Rows (T : Type) where
  lin : alloc.vec.Vec T
  ends : alloc.vec.Vec Std.Usize
  left : alloc.vec.Vec T
  right : alloc.vec.Vec T
  inputs : alloc.vec.Vec (Std.Usize × Std.Usize)

/-- [seed_engine::check::prove::Grid]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Grid where
  sizes : Array Std.Usize 4#usize
  left : alloc.vec.Vec Std.U32
  right : alloc.vec.Vec Std.U32
  lin : alloc.vec.Vec Std.U32
  ends : Option Std.Usize
  reads : Option Std.Usize

/-- [seed_engine::check::prove::Pile]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Pile (T : Type) where
  x : alloc.vec.Vec T
  y : alloc.vec.Vec T
  z : T

/-- [seed_engine::check::prove::Star]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Star where
  e : small.Small
  lin : alloc.vec.Vec Std.U64
  lefts : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64))
  rights : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [seed_engine::check::prove::Weights]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Weights where
  z : alloc.vec.Vec lam.Lam
  w : alloc.vec.Vec lam.Lam
  powers : alloc.vec.Vec lam.Lam

/-- [seed_engine::check::prove::Book]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Book where
  k : check.prove.Rows seed_engine.k.K
  f : check.prove.Rows fq.F
  p : check.prove.Rows fp.P
  a : check.prove.Rows lam.Lam
  b : check.prove.Rows lam.Lam
  g : check.prove.Rows large.Six
  stars : alloc.vec.Vec check.prove.Star
  grids : alloc.vec.Vec check.prove.Grid
  shorts : Std.Usize
  spent : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)

/-- [seed_engine::check::prove::Piles]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Piles where
  k : check.prove.Pile seed_engine.k.K
  f : check.prove.Pile fq.F
  p : check.prove.Pile fp.P
  a : check.prove.Pile lam.Lam
  b : check.prove.Pile lam.Lam
  g : check.prove.Pile large.Six

/-- [seed_engine::check::prove::Told]
    Source: 'seed-engine/src/check/prove.rs' -/
structure check.prove.Told where
  plan : program.Plan
  store : seed_engine.store.Store
  test : program.firm.Test
  check : Std.Usize
  j : Std.Usize
  views : Slice (Array Std.U8 64#usize)
  opened : Slice seed_engine.store.Data
  shadow : Bool
  rest : Slice seed_engine.store.Data
  without : Std.U64

/-- [seed_engine::firm::account::course::Round]
    Source: 'seed-engine/src/firm/account/course.rs' -/
structure firm.account.course.Round where
  all : alloc.vec.Vec program.firm.Load
  taken : alloc.vec.Vec Std.Usize

/-- [seed_engine::firm::account::course::Course]
    Source: 'seed-engine/src/firm/account/course.rs' -/
structure firm.account.course.Course where
  plan : program.Plan
  flat : program.Plan
  check : Option Std.Usize
  commit : Std.Usize
  whole : alloc.vec.Vec program.Place
  rounds : alloc.vec.Vec firm.account.course.Round

/-- [seed_engine::firm::account::course::Left]
    Source: 'seed-engine/src/firm/account/course.rs' -/
structure firm.account.course.Left where
  rest : alloc.vec.Vec store.Data
  inner : alloc.vec.Vec (program.Dot × Std.Usize)
  ends : alloc.vec.Vec store.Data

/-- [seed_engine::firm::account::sheet::Sheet]
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
structure firm.account.sheet.Sheet where
  terms : keys.Terms
  j : Std.Usize
  owner : Option ((Array Std.U8 64#usize) × Std.Usize)
  book : check.prove.Book
  named : alloc.vec.Vec Std.U8
  without : Std.U64

/-- [seed_engine::firm::account::shape::Shape]
    Source: 'seed-engine/src/firm/account/shape.rs' -/
structure firm.account.shape.Shape where
  inputs : Array Std.Usize 7#usize
  blocks : Array (alloc.vec.Vec Std.Usize) 6#usize
  levels : Std.Usize
  rings : alloc.vec.Vec Std.Usize

/-- [seed_engine::firm::account::holder::Decision]
    Source: 'seed-engine/src/firm/account/holder.rs' -/
structure firm.account.holder.Decision where
  cleared : Option Bool
  named : Std.U32

/-- [seed_engine::firm::account::holder::Heard]
    Source: 'seed-engine/src/firm/account/holder.rs' -/
structure firm.account.holder.Heard where
  «by» : alloc.vec.Vec (alloc.vec.Vec store.Data)
  holders : Std.U32
  named : Std.U32

/-- [seed_engine::firm::account::prover::Account]
    Source: 'seed-engine/src/firm/account/prover.rs' -/
structure firm.account.prover.Account where
  j : Std.Usize
  rings : alloc.vec.Vec program.Ring
  summary : Array Std.U8 64#usize
  tail : alloc.vec.Vec Std.U8

/-- [seed_engine::firm::account::prover::Chain]
    Source: 'seed-engine/src/firm/account/prover.rs' -/
structure firm.account.prover.Chain where
  all : alloc.vec.Vec (alloc.vec.Vec store.Data)
  drawn : alloc.vec.Vec mldsa.keccak.Stream

/-- [seed_engine::firm::account::record::Record]
    Source: 'seed-engine/src/firm/account/record.rs' -/
structure firm.account.record.Record where
  views : alloc.vec.Vec (Array Std.U8 64#usize)
  opened : alloc.vec.Vec Std.U8

/-- [seed_engine::firm::mirror::Mirror]
    Source: 'seed-engine/src/firm/mirror.rs' -/
structure firm.mirror.Mirror where
  plan : program.Plan
  store : seed_engine.store.Store
  shown : alloc.vec.Vec (Option (Std.Usize × program.Wire))
  shadow : Bool
  provers : Std.U32
  words : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
    seed_engine.store.Data))

/-- Trait declaration: [seed_engine::firm::account::record::Sent]
    Source: 'seed-engine/src/firm/account/record.rs' -/
structure firm.account.record.Sent (Self : Type) where
  closed : Self → Result Bool
  message : Self → Std.Usize → Std.Usize → Result (Slice Std.U8)
  shadow : Self → Std.Usize → Result (core.result.Result (firm.mirror.Mirror ×
    firm.account.record.Record) Abort)

/-- [seed_engine::firm::account::record::Unread]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.record.Unread := Unit

/-- [seed_engine::firm::account::rows::Shorts]
    Source: 'seed-engine/src/firm/account/rows.rs' -/
structure firm.account.rows.Shorts where
  row : alloc.vec.Vec (Option Std.Usize)
  later : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize × Std.U32)

/-- [seed_engine::firm::probe::Narrow]
    Source: 'seed-engine/src/firm/probe.rs' -/
structure firm.probe.Narrow where
  regions : alloc.vec.Vec program.Region
  nodes : alloc.vec.Vec program.Node
  «from» : alloc.vec.Vec Std.Usize

/-- [seed_engine::firm::probe::Found]
    Source: 'seed-engine/src/firm/probe.rs' -/
structure firm.probe.Found where
  out : alloc.vec.Vec (store.Data × store.Data)
  done : alloc.vec.Vec Bool

/-- [seed_engine::firm::probe::Group]
    Source: 'seed-engine/src/firm/probe.rs' -/
structure firm.probe.Group where
  jobs : alloc.vec.Vec firm.sweep.Job
  «from» : alloc.vec.Vec Std.Usize
  slots : alloc.vec.Vec Std.Usize
  tables : alloc.vec.Vec firm.sweep.Table

/-- [seed_engine::firm::mirror::Needs]
    Source: 'seed-engine/src/firm/mirror.rs' -/
structure firm.mirror.Needs where
  need : alloc.vec.Vec Bool
  drawn : alloc.vec.Vec program.Wire

/-- [seed_engine::firm::audit::Draft]
    Source: 'seed-engine/src/firm/audit.rs' -/
structure firm.audit.Draft where
  terms : keys.Terms
  online : Std.U32
  program : seed_engine.program.Program
  taken : alloc.vec.Vec seed_engine.program.audit.Taken
  refused : Bool

/-- [seed_engine::firm::audit::Audit]
    Source: 'seed-engine/src/firm/audit.rs' -/
structure firm.audit.Audit where
  plan : program.Plan
  check : program.Check
  taken : alloc.vec.Vec program.audit.Taken

end seed_engine
