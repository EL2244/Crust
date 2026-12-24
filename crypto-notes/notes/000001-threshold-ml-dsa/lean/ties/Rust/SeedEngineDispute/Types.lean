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

/-- [seed_engine::firm::dispute::answer::Own]
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
structure firm.dispute.answer.Own (T : Type) where
  me : Std.Usize
  setup : Array Std.U8 64#usize
  crew : firm.crew.Crew
  replay : check.trace.Replay
  word : T
  gap : Slice T

/-- [seed_engine::firm::dispute::sums::Value]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
structure firm.dispute.sums.Value (T : Type) where
  small : Array Std.U64 8#usize
  whole : T

/-- [seed_engine::firm::dispute::field::Base]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
structure firm.dispute.field.Base where
  «class» : firm.pads.Class
  e : small.Small

/-- Trait declaration: [seed_engine::firm::dispute::field::Whole]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
structure firm.dispute.field.Whole (Self : Type) where
  RING : Result program.Ring
  SMALL : Result program.Ring
  checkBigInst : check.Big Self
  small : firm.dispute.field.Base → Array Std.U64 8#usize → Result Self
  same : Self → Self → Result Bool
  is_zero : Self → Result Bool
  power : Std.Usize → Result Self
  along : Slice Std.U32 → Result Self
  coin : mldsa.keccak.Stream → Result (Self × mldsa.keccak.Stream)
  put : Self → alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)
  take : Slice Std.U8 → Result (Option Self)
  lanes : firm.dispute.field.Base → store.Data → Std.Usize → Std.Usize → Slice
    Self → Result Self
  group : firm.dispute.field.Base → store.Data → Std.Usize → Std.Usize →
    Std.Usize → Result Self

/-- [seed_engine::firm::dispute::sums::View]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
structure firm.dispute.sums.View where
  plan : program.Plan
  store : seed_engine.store.Store
  rid : Array Std.U8 64#usize
  views : Slice (Array Std.U8 64#usize)
  without : Std.U64

/-- [seed_engine::firm::dispute::rows::Reads]
    Source: 'seed-engine/src/firm/dispute/rows.rs' -/
structure firm.dispute.rows.Reads where
  lanes : alloc.vec.Vec (program.Wire × Std.Usize)
  pairs : Std.Usize
  linear : alloc.vec.Vec (Bool × Std.Usize)

/-- [seed_engine::firm::dispute::asks::Spot]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
structure firm.dispute.asks.Spot where
  «class» : firm.pads.Class
  «at» : Std.Usize
  count : Std.Usize
  step : Std.Usize

/-- [seed_engine::firm::dispute::Read]
    Source: 'seed-engine/src/firm/dispute.rs' -/
inductive firm.dispute.Read where
| Lane : program.Wire → Std.Usize → firm.dispute.Read
| Carried : Std.Usize → firm.dispute.Read
def _root_.seed_engine.firm.dispute.Read.read_discriminant (x : firm.dispute.Read) : Std.Isize :=
  match x with
  | firm.dispute.Read.Lane .. => 0#isize
  | firm.dispute.Read.Carried .. => 1#isize
instance firm.dispute.Read.discriminant : Discriminant (firm.dispute.Read) Std.Isize := ⟨firm.dispute.Read.read_discriminant⟩

/-- Trait declaration: [seed_engine::firm::dispute::Outer]
    Source: 'seed-engine/src/firm/dispute.rs' -/
structure firm.dispute.Outer (Self : Type) where
  reads : Self → program.Wire → Std.Usize → Result ((alloc.vec.Vec
    (firm.dispute.Read × Std.U32)) × Std.U32)

/-- Trait declaration: [seed_engine::firm::dispute::Held]
    Source: 'seed-engine/src/firm/dispute.rs' -/
structure firm.dispute.Held (Self : Type) where
  OuterInst : firm.dispute.Outer Self
  carried : Self → Std.Usize → Result (Option Std.U32)
  carried_wide : Self → Std.Usize → Result (Option (Array Std.U64 8#usize))

/-- [seed_engine::firm::dispute::folds::Shape]
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
structure firm.dispute.folds.Shape where
  early : Std.Usize
  size : Std.Usize
  kept : Std.Usize

/-- [seed_engine::firm::dispute::asks::Ask]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
structure firm.dispute.asks.Ask where
  kind : Std.Usize
  test : Std.Usize
  n : Array Std.Usize 5#usize

/-- [seed_engine::firm::dispute::field::Reader]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
structure firm.dispute.field.Reader where
  «at» : Std.Usize
  good : Bool

/-- [seed_engine::firm::dispute::field::Curve]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
structure firm.dispute.field.Curve (T : Type) where
  f : Std.Usize
  rest : alloc.vec.Vec (alloc.vec.Vec T)
  slots : alloc.vec.Vec (alloc.vec.Vec T)

/-- [seed_engine::firm::dispute::walk::levels::Node]
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
structure firm.dispute.walk.levels.Node where
  place : Std.Usize
  m : Std.Usize
  «at» : Std.Usize
  mask : Option program.Wire

/-- [seed_engine::firm::dispute::walk::Wait]
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
inductive firm.dispute.walk.Wait (T : Type) where
| Start : firm.dispute.walk.Wait T
| Levels :
  alloc.vec.Vec (alloc.vec.Vec T) →
  alloc.vec.Vec (alloc.vec.Vec T) →
  firm.dispute.walk.Wait T
| Sum : alloc.vec.Vec T → firm.dispute.walk.Wait T
| Term : alloc.vec.Vec T → firm.dispute.walk.Wait T
| Part : alloc.vec.Vec (Array Std.U64 8#usize) → firm.dispute.walk.Wait T
| Pads : alloc.vec.Vec (firm.dispute.sums.Value T) → firm.dispute.walk.Wait T
| Ties : alloc.vec.Vec (alloc.vec.Vec T) → firm.dispute.walk.Wait T
| Claim :
  firm.spot.Spot →
  ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) →
  firm.dispute.walk.Wait T
| Key :
  firm.spot.Spot →
  Array firm.spot.Signed 2#usize →
  firm.dispute.walk.Wait T
| Over : firm.dispute.walk.Wait T
def _root_.seed_engine.firm.dispute.walk.Wait.read_discriminant {T : Type} (x : firm.dispute.walk.Wait T) : Std.Isize :=
  match x with
  | firm.dispute.walk.Wait.Start .. => 0#isize
  | firm.dispute.walk.Wait.Levels .. => 1#isize
  | firm.dispute.walk.Wait.Sum .. => 2#isize
  | firm.dispute.walk.Wait.Term .. => 3#isize
  | firm.dispute.walk.Wait.Part .. => 4#isize
  | firm.dispute.walk.Wait.Pads .. => 5#isize
  | firm.dispute.walk.Wait.Ties .. => 6#isize
  | firm.dispute.walk.Wait.Claim .. => 7#isize
  | firm.dispute.walk.Wait.Key .. => 8#isize
  | firm.dispute.walk.Wait.Over .. => 9#isize
instance firm.dispute.walk.Wait.discriminant {T : Type} : Discriminant (firm.dispute.walk.Wait T) Std.Isize := ⟨firm.dispute.walk.Wait.read_discriminant⟩

/-- [seed_engine::firm::dispute::walk::Walk]
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
structure firm.dispute.walk.Walk (T : Type) where
  «public» : firm.dispute.asks.Public T
  curve : firm.dispute.field.Curve T
  all : alloc.vec.Vec Std.Usize
  factors : alloc.vec.Vec (alloc.vec.Vec T)
  ask : firm.dispute.asks.Ask
  asked : Std.U32
  wait : firm.dispute.walk.Wait T

/-- [seed_engine::firm::dispute::Basic]
    Source: 'seed-engine/src/firm/dispute.rs' -/
inductive firm.dispute.Basic where
| Join : firm.dispute.Basic
| Word : program.Ring → firm.dispute.Basic
| Lane : program.Wire → Std.Usize → firm.dispute.Basic
| Carried : program.Ring → Std.Usize → firm.dispute.Basic
def _root_.seed_engine.firm.dispute.Basic.read_discriminant (x : firm.dispute.Basic) : Std.Isize :=
  match x with
  | firm.dispute.Basic.Join .. => 0#isize
  | firm.dispute.Basic.Word .. => 1#isize
  | firm.dispute.Basic.Lane .. => 2#isize
  | firm.dispute.Basic.Carried .. => 3#isize
instance firm.dispute.Basic.discriminant : Discriminant (firm.dispute.Basic) Std.Isize := ⟨firm.dispute.Basic.read_discriminant⟩

/-- [seed_engine::firm::dispute::Next]
    Source: 'seed-engine/src/firm/dispute.rs' -/
inductive firm.dispute.Next where
| Ask : Std.U32 → alloc.vec.Vec Std.U8 → firm.dispute.Next
| Key : alloc.vec.Vec Std.U8 → firm.dispute.Next
| Accounts : firm.dispute.Basic → alloc.vec.Vec store.Data → firm.dispute.Next
| End : firm.Fault → firm.dispute.Next
def _root_.seed_engine.firm.dispute.Next.read_discriminant (x : firm.dispute.Next) : Std.Isize :=
  match x with
  | firm.dispute.Next.Ask .. => 0#isize
  | firm.dispute.Next.Key .. => 1#isize
  | firm.dispute.Next.Accounts .. => 2#isize
  | firm.dispute.Next.End .. => 3#isize
instance firm.dispute.Next.discriminant : Discriminant (firm.dispute.Next) Std.Isize := ⟨firm.dispute.Next.read_discriminant⟩

/-- [seed_engine::firm::dispute::walk::pads::Under]
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
structure firm.dispute.walk.pads.Under where
  place : Std.Usize
  lane : Std.Usize
  carrier : ((alloc.vec.Vec program.firm.Load) × Std.Usize × Std.Usize)
  element : Std.Usize
  all : alloc.vec.Vec (Array Std.Usize 4#usize)
  sets : alloc.vec.Vec Std.U32

/-- [seed_engine::firm::dispute::walk::pads::Said]
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
structure firm.dispute.walk.pads.Said where
  «by» : Std.Usize
  rank : Std.Usize
  «from» : Std.Usize
  «to» : Std.Usize

/-- [seed_engine::firm::dispute::walk::pads::Heard]
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
structure firm.dispute.walk.pads.Heard where
  first : alloc.vec.Vec (Option firm.dispute.walk.pads.Said)
  other : Option (Std.Usize × firm.dispute.walk.pads.Said ×
    firm.dispute.walk.pads.Said)

/-- [seed_engine::firm::dispute::walk::Desk]
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
structure firm.dispute.walk.Desk where
  v : firm.dispute.sums.View
  setup : Array Std.U8 64#usize
  log : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))

/-- [seed_engine::firm::dispute::walk::parts::Form]
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
structure firm.dispute.walk.parts.Form (T : Type) where
  whole : alloc.vec.Vec Bool
  factors : alloc.vec.Vec T
  reads : alloc.vec.Vec firm.dispute.Read

/-- [seed_engine::firm::dispute::walk::start::Blind]
    Source: 'seed-engine/src/firm/dispute/walk/start.rs' -/
structure firm.dispute.walk.start.Blind where
  wire : program.Wire
  tested : Std.Usize
  slot : Std.Usize
  «at» : Std.Usize
  part : Option Std.Usize

/-- [seed_engine::firm::dispute::Branch]
    Source: 'seed-engine/src/firm/dispute.rs' -/
inductive firm.dispute.Branch where
| None : firm.dispute.Branch
| K : firm.dispute.walk.Walk k.K → firm.dispute.Branch
| F : firm.dispute.walk.Walk fq.F → firm.dispute.Branch
| P : firm.dispute.walk.Walk fp.P → firm.dispute.Branch
| L : firm.dispute.walk.Walk lam.Lam → firm.dispute.Branch
def _root_.seed_engine.firm.dispute.Branch.read_discriminant (x : firm.dispute.Branch) : Std.Isize :=
  match x with
  | firm.dispute.Branch.None .. => 0#isize
  | firm.dispute.Branch.K .. => 1#isize
  | firm.dispute.Branch.F .. => 2#isize
  | firm.dispute.Branch.P .. => 3#isize
  | firm.dispute.Branch.L .. => 4#isize
instance firm.dispute.Branch.discriminant : Discriminant (firm.dispute.Branch) Std.Isize := ⟨firm.dispute.Branch.read_discriminant⟩

/-- [seed_engine::firm::dispute::Search]
    Source: 'seed-engine/src/firm/dispute.rs' -/
structure firm.dispute.Search where
  plan : program.Plan
  store : seed_engine.store.Store
  views : alloc.vec.Vec (Array Std.U8 64#usize)
  log : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  setup : Array Std.U8 64#usize
  cache : firm.dispute.sums.Cache
  branch : firm.dispute.Branch
  asked : Std.Usize
  without : Std.U64

end seed_engine
