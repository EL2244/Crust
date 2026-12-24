-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.SeedEngine.Funs
import Rust.MoulinCore.Funs
import Rust.Frazil.Funs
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
import Rust.SeedEngineAccount.Funs
import Rust.SeedEngineDispute.Funs
import Rust.FrazilRun.Funs
import Rust.FrazilParts.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

/-- [frazil_robust::draw::OfAttempt]
    Source: 'frazil-robust/src/draw.rs' -/
structure draw.OfAttempt where
  mask : alloc.vec.Vec Std.U32
  lanes : alloc.vec.Vec Std.U32
  r : alloc.vec.Vec Std.U64
  u : alloc.vec.Vec Std.U64

/-- [frazil_robust::ahead::Nonce]
    Source: 'frazil-robust/src/ahead.rs' -/
structure ahead.Nonce where
  x : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  drawn : draw.OfAttempt
  described : alloc.vec.Vec Std.U8
  keys : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)
  message : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  salt : zeroize.Zeroizing (Array Std.U8 32#usize)

/-- [frazil_robust::draw::OfKit]
    Source: 'frazil-robust/src/draw.rs' -/
structure draw.OfKit where
  mask : Std.U64
  scaled : Array Std.U32 8#usize

/-- [frazil_robust::dead::Aid]
    Source: 'frazil-robust/src/dead.rs' -/
structure dead.Aid where
  slots : Std.Usize
  covered : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec (Std.U64 × Std.U64)))))

/-- [frazil_robust::dead::Own]
    Source: 'frazil-robust/src/dead.rs' -/
structure dead.Own where
  aid : dead.Aid
  kits : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit)

/-- [frazil_robust::batch::Row]
    Source: 'frazil-robust/src/batch.rs' -/
structure batch.Row where
  x : seed_engine.program.Wire
  key : seed_engine.program.Wire
  minus : seed_engine.program.Wire
  shown : seed_engine.program.Public

/-- [frazil_robust::batch::Opening]
    Source: 'frazil-robust/src/batch.rs' -/
structure batch.Opening where
  rows : alloc.vec.Vec batch.Row
  check : seed_engine.program.Check

/-- [frazil_robust::batch::Layout]
    Source: 'frazil-robust/src/batch.rs' -/
structure batch.Layout where
  nonces : alloc.vec.Vec (Array (alloc.vec.Vec frazil.batch.Lift) 2#usize)
  kits : alloc.vec.Vec frazil.batch.Kits
  kept : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Public)

/-- [frazil_robust::ahead::Stage]
    Source: 'frazil-robust/src/ahead.rs' -/
inductive ahead.Stage where
| Batch : seed_engine.run.Run → batch.Layout → ahead.Stage
| Dead : seed_engine.run.Run → dead.Own → ahead.Stage
| Run : seed_engine.run.Run → batch.Opening → ahead.Stage
| Passed : ahead.Stage
| Over : ahead.Stage
def _root_.frazil_robust.ahead.Stage.read_discriminant (x : ahead.Stage) : Std.Isize :=
  match x with
  | ahead.Stage.Batch .. => 0#isize
  | ahead.Stage.Dead .. => 1#isize
  | ahead.Stage.Run .. => 2#isize
  | ahead.Stage.Passed .. => 3#isize
  | ahead.Stage.Over .. => 4#isize
instance ahead.Stage.discriminant : Discriminant (ahead.Stage) Std.Isize := ⟨ahead.Stage.read_discriminant⟩

/-- [frazil_robust::items::Order]
    Source: 'frazil-robust/src/items.rs' -/
structure items.Order where
  attempts : Std.Usize
  kits : Std.Usize
  coins : Std.Usize
  short : Bool
  late : Array Std.U8 32#usize

/-- [frazil_robust::items::Source]
    Source: 'frazil-robust/src/items.rs' -/
structure items.Source where
  birth : seed_engine.firm.tally.Birth
  order : items.Order
  rid : Array Std.U8 64#usize
  slots : Std.Usize

/-- [frazil_robust::ahead::Ahead]
    Source: 'frazil-robust/src/ahead.rs' -/
structure ahead.Ahead where
  source : items.Source
  stage : ahead.Stage
  digest : Array Std.U8 64#usize
  last : Array Std.U8 64#usize
  nonces : alloc.vec.Vec (Option ahead.Nonce)
  kits : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit)
  audited : alloc.vec.Vec Std.Usize
  late : Option (Array Std.U8 32#usize)
  single : Bool
  proved : Bool

/-- Trait declaration: [frazil_robust::batch::Replies]
    Source: 'frazil-robust/src/batch.rs' -/
structure batch.Replies (Self : Type) where
  wide : Self → seed_engine.program.Public → Result (Slice Std.U64)
  bits : Self → seed_engine.program.Public → Result (Slice Std.U64)

/-- [frazil_robust::commit::At]
    Source: 'frazil-robust/src/commit.rs' -/
structure commit.At where
  rid : Array Std.U8 64#usize
  index : Std.Usize
  slot : Std.Usize
  panels : Array Std.U32 2#usize

/-- [frazil_robust::items::Told]
    Source: 'frazil-robust/src/items.rs' -/
structure items.Told where
  shown : Std.U32
  kept : Std.U128

/-- [frazil_robust::items::Kit]
    Source: 'frazil-robust/src/items.rs' -/
structure items.Kit where
  mask : Std.U64
  bits : alloc.vec.Vec Std.U8
  told : items.Told

/-- [frazil_robust::stock::Mark]
    Source: 'frazil-robust/src/stock.rs' -/
inductive stock.Mark where
| Sent : stock.Mark
| Free : stock.Mark
| Listed : stock.Mark
| Masked : stock.Mark
def _root_.frazil_robust.stock.Mark.read_discriminant (x : stock.Mark) : Std.Isize :=
  match x with
  | stock.Mark.Sent .. => 0#isize
  | stock.Mark.Free .. => 1#isize
  | stock.Mark.Listed .. => 2#isize
  | stock.Mark.Masked .. => 3#isize
instance stock.Mark.discriminant : Discriminant (stock.Mark) Std.Isize := ⟨stock.Mark.read_discriminant⟩

/-- [frazil_robust::audit::Opening]
    Source: 'frazil-robust/src/audit.rs' -/
structure audit.Opening where
  salt : Array Std.U8 32#usize
  keys : alloc.vec.Vec seed_engine.k.K
  centres : Array (alloc.vec.Vec Std.U64) 2#usize
  mask : alloc.vec.Vec Std.U32

/-- [frazil_robust::items::Attempt]
    Source: 'frazil-robust/src/items.rs' -/
structure items.Attempt where
  lanes : alloc.vec.Vec Std.U32
  u : alloc.vec.Vec Std.U64
  shown : alloc.vec.Vec Std.U32

/-- [frazil_robust::stock::Ready]
    Source: 'frazil-robust/src/stock.rs' -/
structure stock.Ready where
  data : items.Attempt
  w : alloc.vec.Vec Std.U16
  d : Array Std.U8 64#usize
  mark : stock.Mark

/-- [frazil_robust::audit::Sums]
    Source: 'frazil-robust/src/audit.rs' -/
structure audit.Sums where
  x : Array (alloc.vec.Vec Std.U64) 2#usize
  mu : seed_engine.fq.F
  keys : seed_engine.k.K

/-- [frazil_robust::holder::Holder]
    Source: 'frazil-robust/src/holder.rs' -/
structure holder.Holder where
  share : frazil.key.Share
  keys : seed_engine.keys.Keys
  signer : seed_engine.firm.claims.Signer
  roster : seed_engine.firm.claims.Roster
  crew : seed_engine.firm.crew.Crew
  layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  table : moulin_core.pick.OffsetTable
  without : (Std.U64 × Std.U64)

/-- [frazil_robust::letter::Reader]
    Source: 'frazil-robust/src/letter.rs' -/
@[reducible]
def _root_.frazil_robust.letter.Reader := Std.Usize

/-- [frazil_robust::stock::Held]
    Source: 'frazil-robust/src/stock.rs' -/
structure stock.Held where
  digest : Array Std.U8 64#usize
  source : items.Source
  attempts : alloc.vec.Vec (Option stock.Ready)
  kits : alloc.vec.Vec (Option (items.Kit × stock.Mark))
  coins : alloc.vec.Vec Bool
  waits : Bool

/-- [frazil_robust::stock::Stock]
    Source: 'frazil-robust/src/stock.rs' -/
@[reducible]
def _root_.frazil_robust.stock.Stock := alloc.vec.Vec stock.Held

/-- [frazil_robust::draw::Task]
    Source: 'frazil-robust/src/draw.rs' -/
structure draw.Task where
  lanes : Std.Usize
  pieces : seed_engine.pieces.Pieces
  m : frazil.draw.Modulus
  q : alloc.vec.Vec frazil.sources.OverQ
  p : frazil.sources.OverP
  x : alloc.vec.Vec (Array Std.U32 2#usize)

/-- [frazil_robust::draw::Sums]
    Source: 'frazil-robust/src/draw.rs' -/
structure draw.Sums where
  mask : alloc.vec.Vec Std.U64
  lanes : alloc.vec.Vec Std.U64
  ring : alloc.vec.Vec Std.U32
  low : alloc.vec.Vec Std.U64
  high : alloc.vec.Vec Std.U64

/-- [frazil_robust::draw::Kits]
    Source: 'frazil-robust/src/draw.rs' -/
structure draw.Kits where
  masks : alloc.vec.Vec Std.U128
  scaled : alloc.vec.Vec (Array Std.U32 8#usize)

/-- [frazil_robust::draw::Weights]
    Source: 'frazil-robust/src/draw.rs' -/
structure draw.Weights where
  ring : Array Std.U32 8#usize
  q : Array Std.U32 16#usize
  p : Std.U64
  halves : Array Std.U64 4#usize

/-- [frazil_robust::draw::Slot]
    Source: 'frazil-robust/src/draw.rs' -/
structure draw.Slot where
  «over» : frazil.draw.OverRing
  these : alloc.vec.Vec Std.Usize
  those : alloc.vec.Vec Std.Usize
  sums : alloc.vec.Vec draw.Sums
  kits : draw.Kits
  runs : alloc.vec.Vec (Std.Usize × Std.Usize)
  words : alloc.vec.Vec Std.U64

/-- [frazil_robust::audit::Weights]
    Source: 'frazil-robust/src/audit.rs' -/
structure audit.Weights where
  x : Array (alloc.vec.Vec Std.U32) 2#usize
  mu : alloc.vec.Vec seed_engine.fq.F
  keys : alloc.vec.Vec seed_engine.k.K

/-- [frazil_robust::case::Rows]
    Source: 'frazil-robust/src/case.rs' -/
structure case.Rows where
  terms : seed_engine.keys.Terms
  mirror : seed_engine.firm.mirror.Mirror
  record : seed_engine.firm.account.record.Record
  rid : Array Std.U8 64#usize
  check : seed_engine.program.Check

/-- [frazil_robust::case::Sheets]
    Source: 'frazil-robust/src/case.rs' -/
inductive case.Sheets where
| Made : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet → case.Sheets
| Due : case.Rows → case.Sheets
def _root_.frazil_robust.case.Sheets.read_discriminant (x : case.Sheets) : Std.Isize :=
  match x with
  | case.Sheets.Made .. => 0#isize
  | case.Sheets.Due .. => 1#isize
instance case.Sheets.discriminant : Discriminant (case.Sheets) Std.Isize := ⟨case.Sheets.read_discriminant⟩

/-- [frazil_robust::story::Quarrel]
    Source: 'frazil-robust/src/story.rs' -/
structure story.Quarrel where
  d : Array Std.U8 64#usize
  height : Std.Usize
  dl : Array Std.U8 64#usize

/-- [frazil_robust::story::Open]
    Source: 'frazil-robust/src/story.rs' -/
structure story.Open where
  k : alloc.vec.Vec seed_engine.k.K
  p : alloc.vec.Vec seed_engine.large.Six

/-- [frazil_robust::story::Bunch]
    Source: 'frazil-robust/src/story.rs' -/
structure story.Bunch where
  d : Array Std.U8 64#usize
  kind : Std.U8
  position : Std.Usize
  «end» : Std.Usize
  count : Std.Usize

/-- [frazil_robust::story::Step]
    Source: 'frazil-robust/src/story.rs' -/
structure story.Step where
  d : Array Std.U8 64#usize
  masked : Std.Usize
  released : Std.Usize

/-- [frazil_robust::story::Position]
    Source: 'frazil-robust/src/story.rs' -/
structure story.Position where
  attempt : (Std.Usize × Std.Usize)
  kit : (Std.Usize × Std.Usize)
  shown : alloc.vec.Vec Std.U32
  told : items.Told

/-- [frazil_robust::story::Story]
    Source: 'frazil-robust/src/story.rs' -/
structure story.Story where
  signers : Std.U32
  sources : alloc.vec.Vec items.Source
  coin : (Std.Usize × Std.Usize)
  positions : alloc.vec.Vec story.Position
  first : Array Std.U8 64#usize
  shown : alloc.vec.Vec Std.U8
  steps : alloc.vec.Vec story.Step
  hashes : alloc.vec.Vec (Array Std.U8 48#usize)
  numbers : alloc.vec.Vec Std.U64

/-- [frazil_robust::rebuild::Masks]
    Source: 'frazil-robust/src/rebuild.rs' -/
structure rebuild.Masks where
  e : seed_engine.small.Small
  n : Std.Usize
  signers : Std.U32
  runs : alloc.vec.Vec (Std.Usize × Std.Usize)
  place : alloc.vec.Vec Std.Usize
  factors : alloc.vec.Vec (Std.U8 × Std.U64)
  words : alloc.vec.Vec Std.U64
  planes : alloc.vec.Vec seed_engine.k.K
  sums : alloc.vec.Vec Std.U128

/-- [frazil_robust::rebuild::Wants]
    Source: 'frazil-robust/src/rebuild.rs' -/
structure rebuild.Wants where
  k : alloc.vec.Vec (Std.Usize × frazil.sources.Want)
  p : alloc.vec.Vec (Std.Usize × frazil.sources.Want)

/-- [frazil_robust::case::Parts]
    Source: 'frazil-robust/src/case.rs' -/
structure case.Parts where
  left : alloc.vec.Vec seed_engine.k.K
  slots : alloc.vec.Vec Std.Usize
  right : alloc.vec.Vec seed_engine.k.K
  linear : alloc.vec.Vec seed_engine.k.K
  blinds : alloc.vec.Vec seed_engine.large.Six
  gaps : alloc.vec.Vec seed_engine.large.Six
  rest : seed_engine.large.Six
  weights : Array Std.Usize 2#usize
  points : Array Std.Usize 2#usize

/-- [frazil_robust::case::Shadow]
    Source: 'frazil-robust/src/case.rs' -/
structure case.Shadow where
  right : alloc.vec.Vec seed_engine.k.K
  gaps : alloc.vec.Vec seed_engine.large.Six
  p : seed_engine.large.Six

/-- [frazil_robust::holder::Holders]
    Source: 'frazil-robust/src/holder.rs' -/
structure holder.Holders where
  kems : Array Std.U8 64#usize
  claims : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [frazil_robust::coordinator::Blame]
    Source: 'frazil-robust/src/coordinator.rs' -/
structure coordinator.Blame where
  named : Std.U32
  late : Std.U32

/-- [frazil_robust::coordinator::after::Sums]
    Source: 'frazil-robust/src/coordinator/after.rs' -/
structure coordinator.after.Sums where
  late : Array Std.U8 32#usize
  sums : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)
  places : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  blame : coordinator.Blame

/-- [frazil_robust::coordinator::after::Stage]
    Source: 'frazil-robust/src/coordinator/after.rs' -/
inductive coordinator.after.Stage where
| Lanes : coordinator.after.Sums → coordinator.after.Stage
| Places : coordinator.Blame → coordinator.after.Stage
| Dispute : story.Quarrel → coordinator.after.Stage
| Signs :
  story.Quarrel →
  (Std.Usize × Std.Usize) →
  Std.Usize →
  Array (alloc.vec.Vec Std.U8) 2#usize →
  coordinator.after.Stage
| Pair :
  story.Quarrel →
  Std.Usize →
  alloc.vec.Vec seed_engine.firm.spot.Signed →
  alloc.vec.Vec Std.U8 →
  coordinator.after.Stage
def _root_.frazil_robust.coordinator.after.Stage.read_discriminant (x : coordinator.after.Stage) : Std.Isize :=
  match x with
  | coordinator.after.Stage.Lanes .. => 0#isize
  | coordinator.after.Stage.Places .. => 1#isize
  | coordinator.after.Stage.Dispute .. => 2#isize
  | coordinator.after.Stage.Signs .. => 3#isize
  | coordinator.after.Stage.Pair .. => 4#isize
instance coordinator.after.Stage.discriminant : Discriminant (coordinator.after.Stage) Std.Isize := ⟨coordinator.after.Stage.read_discriminant⟩

/-- [frazil_robust::coordinator::run::Signer]
    Source: 'frazil-robust/src/coordinator/run.rs' -/
structure coordinator.run.Signer where
  sent : Array story.Open 5#usize
  terms : alloc.vec.Vec ((alloc.vec.Vec seed_engine.k.K) × (Array Std.U8
    64#usize))
  chain : Option (Array Std.U8 64#usize)
  accept : alloc.vec.Vec Std.U8
  bundles : alloc.vec.Vec Std.U32

/-- [frazil_robust::coordinator::run::Run]
    Source: 'frazil-robust/src/coordinator/run.rs' -/
structure coordinator.run.Run where
  story : frazil_robust.story.Story
  mu : Array Std.U8 64#usize
  coin : frazil.view.Name
  positions : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)
  digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)
  picks : alloc.vec.Vec frazil.view.Picked
  signers : alloc.vec.Vec coordinator.run.Signer
  missed : Std.U32
  shown : Option (Array Std.U32 2#usize)
  cut : Std.U32
  e : alloc.vec.Vec Std.U32

/-- [frazil_robust::watch::Inquiry]
    Source: 'frazil-robust/src/watch.rs' -/
structure watch.Inquiry where
  provers : Std.U32
  ask : alloc.vec.Vec Std.U8
  case : alloc.vec.Vec Std.U8
  beside : alloc.vec.Vec Std.U8
  shadows : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet
  run : Option (seed_engine.relay.Relay × frazil_robust.case.Rows)

/-- [frazil_robust::coordinator::after::Heard]
    Source: 'frazil-robust/src/coordinator/after.rs' -/
structure coordinator.after.Heard where
  inquiry : watch.Inquiry
  accounts : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))
  blame : coordinator.Blame

/-- [frazil_robust::watch::Kept]
    Source: 'frazil-robust/src/watch.rs' -/
structure watch.Kept where
  e : alloc.vec.Vec Std.U32
  w : alloc.vec.Vec Std.U16
  d : Array Std.U8 64#usize
  shown : alloc.vec.Vec Std.U32

/-- [frazil_robust::watch::Stored]
    Source: 'frazil-robust/src/watch.rs' -/
structure watch.Stored where
  digest : Array Std.U8 64#usize
  source : items.Source
  attempts : alloc.vec.Vec (Option watch.Kept)
  kits : alloc.vec.Vec items.Told

/-- [frazil_robust::watch::Stage]
    Source: 'frazil-robust/src/watch.rs' -/
inductive watch.Stage where
| Batch : seed_engine.relay.Relay → batch.Layout → Bool → watch.Stage
| Dead : seed_engine.firm.dispute.Search → dead.Aid → Std.U32 → watch.Stage
| Run : seed_engine.relay.Relay → batch.Opening → watch.Stage
| Passed : watch.Stage
| Sums : Array Std.U8 32#usize → watch.Stage
| Keys : watch.Stage
| Over : watch.Stage
def _root_.frazil_robust.watch.Stage.read_discriminant (x : watch.Stage) : Std.Isize :=
  match x with
  | watch.Stage.Batch .. => 0#isize
  | watch.Stage.Dead .. => 1#isize
  | watch.Stage.Run .. => 2#isize
  | watch.Stage.Passed .. => 3#isize
  | watch.Stage.Sums .. => 4#isize
  | watch.Stage.Keys .. => 5#isize
  | watch.Stage.Over .. => 6#isize
instance watch.Stage.discriminant : Discriminant (watch.Stage) Std.Isize := ⟨watch.Stage.read_discriminant⟩

/-- [frazil_robust::watch::Watch]
    Source: 'frazil-robust/src/watch.rs' -/
structure watch.Watch where
  source : items.Source
  terms : seed_engine.keys.Terms
  stage : watch.Stage
  coins : zeroize.Zeroizing (Array Std.U8 32#usize)
  digest : Array Std.U8 64#usize
  last : Array Std.U8 64#usize
  roots : alloc.vec.Vec (Array Std.U8 64#usize)
  described : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  shown : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  kits : alloc.vec.Vec items.Told
  audited : alloc.vec.Vec Std.Usize
  opened : alloc.vec.Vec (alloc.vec.Vec audit.Opening)
  sums : alloc.vec.Vec (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U16)))
  without : Std.U64

/-- [frazil_robust::coordinator::trial::Exhibit]
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
structure coordinator.trial.Exhibit where
  body : alloc.vec.Vec Std.U8
  head : alloc.vec.Vec Std.U8
  tag : seed_engine.firm.claims.Tag
  on : Array Std.U8 64#usize
  rings : alloc.vec.Vec seed_engine.program.Ring

/-- [frazil_robust::coordinator::trial::Then]
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
inductive coordinator.trial.Then where
| Batch : watch.Watch → coordinator.trial.Then
| Lanes : coordinator.run.Run → coordinator.after.Sums → coordinator.trial.Then
| Dispute : coordinator.run.Run → coordinator.trial.Then
def _root_.frazil_robust.coordinator.trial.Then.read_discriminant (x : coordinator.trial.Then) : Std.Isize :=
  match x with
  | coordinator.trial.Then.Batch .. => 0#isize
  | coordinator.trial.Then.Lanes .. => 1#isize
  | coordinator.trial.Then.Dispute .. => 2#isize
instance coordinator.trial.Then.discriminant : Discriminant (coordinator.trial.Then) Std.Isize := ⟨coordinator.trial.Then.read_discriminant⟩

/-- [frazil_robust::coordinator::trial::Trial]
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
structure coordinator.trial.Trial where
  inquiry : watch.Inquiry
  accounts : Option (alloc.vec.Vec seed_engine.firm.account.prover.Account)
  blame : coordinator.Blame
  «then» : coordinator.trial.Then

/-- [frazil_robust::coordinator::Job]
    Source: 'frazil-robust/src/coordinator.rs' -/
inductive coordinator.Job where
| None : coordinator.Job
| Salts : items.Order → Std.U32 → coordinator.Job
| Batch : watch.Watch → coordinator.Job
| List : coordinator.run.Run → coordinator.Job
| After : coordinator.run.Run → coordinator.after.Stage → coordinator.Job
| Trial : coordinator.trial.Trial → coordinator.Job
| Exhibit : coordinator.trial.Exhibit → coordinator.Job
def _root_.frazil_robust.coordinator.Job.read_discriminant (x : coordinator.Job) : Std.Isize :=
  match x with
  | coordinator.Job.None .. => 0#isize
  | coordinator.Job.Salts .. => 1#isize
  | coordinator.Job.Batch .. => 2#isize
  | coordinator.Job.List .. => 3#isize
  | coordinator.Job.After .. => 4#isize
  | coordinator.Job.Trial .. => 5#isize
  | coordinator.Job.Exhibit .. => 6#isize
instance coordinator.Job.discriminant : Discriminant (coordinator.Job) Std.Isize := ⟨coordinator.Job.read_discriminant⟩

/-- [frazil_robust::coordinator::Choice]
    Source: 'frazil-robust/src/coordinator.rs' -/
structure coordinator.Choice where
  preparers : Std.U32
  signers : Std.U32
  audited : Std.Usize
  certify : Bool

/-- [frazil_robust::coordinator::Counts]
    Source: 'frazil-robust/src/coordinator.rs' -/
structure coordinator.Counts where
  lists : Std.U64
  masked : Std.U64
  bodies : Std.U64
  tested : Std.U64
  passed : Std.U64
  refused : Std.U64
  spent : Array Std.U64 3#usize
  disputes : Std.U64
  trials : Std.U64
  events : Std.U64
  lost : Std.U64

/-- [frazil_robust::coordinator::Coordinator]
    Source: 'frazil-robust/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : frazil.key.Group
  terms : seed_engine.keys.Terms
  roster : seed_engine.firm.claims.Roster
  table : moulin_core.pick.OffsetTable
  verifier : mldsa.verify.PublicKey
  schedule : frazil.coordinator.Schedule
  coins : ((zeroize.Zeroizing (Array Std.U8 32#usize)) × Std.U64)
  broken : Bool
  named : Std.U32
  late : alloc.vec.Vec Std.Usize
  stays : alloc.vec.Vec Std.U64
  batches : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32)
  free : Array (alloc.vec.Vec frazil.view.Name) 3#usize
  owed : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  number : Std.U64
  asked : Std.U32
  counted : alloc.vec.Vec Std.Usize
  written : Std.U32
  job : coordinator.Job
  beside : Option (coordinator.run.Run × (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  task : Option (Array Std.U8 64#usize)
  signing : Bool
  docket : alloc.vec.Vec coordinator.trial.Exhibit
  riding : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  again : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  choice : coordinator.Choice
  certificates : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))
  counts : coordinator.Counts

/-- [frazil_robust::coordinator::Letters]
    Source: 'frazil-robust/src/coordinator.rs' -/
structure coordinator.Letters where
  number : Std.U64
  «to» : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))

/-- [frazil_robust::coordinator::Turn]
    Source: 'frazil-robust/src/coordinator.rs' -/
inductive coordinator.Turn where
| Send : coordinator.Letters → coordinator.Turn
| Deliver : coordinator.Letters → coordinator.Turn
| Signed : alloc.vec.Vec Std.U8 → coordinator.Letters → coordinator.Turn
| Empty : coordinator.Turn
def _root_.frazil_robust.coordinator.Turn.read_discriminant (x : coordinator.Turn) : Std.Isize :=
  match x with
  | coordinator.Turn.Send .. => 0#isize
  | coordinator.Turn.Deliver .. => 1#isize
  | coordinator.Turn.Signed .. => 2#isize
  | coordinator.Turn.Empty .. => 3#isize
instance coordinator.Turn.discriminant : Discriminant (coordinator.Turn) Std.Isize := ⟨coordinator.Turn.read_discriminant⟩

/-- [frazil_robust::coordinator::run::End]
    Source: 'frazil-robust/src/coordinator/run.rs' -/
inductive coordinator.run.End where
| Refused : coordinator.run.End
| Missed : coordinator.run.End
| Passed : coordinator.run.End
def _root_.frazil_robust.coordinator.run.End.read_discriminant (x : coordinator.run.End) : Std.Isize :=
  match x with
  | coordinator.run.End.Refused .. => 0#isize
  | coordinator.run.End.Missed .. => 1#isize
  | coordinator.run.End.Passed .. => 2#isize
instance coordinator.run.End.discriminant : Discriminant (coordinator.run.End) Std.Isize := ⟨coordinator.run.End.read_discriminant⟩

/-- [frazil_robust::coordinator::run::Parts]
    Source: 'frazil-robust/src/coordinator/run.rs' -/
structure coordinator.run.Parts where
  first : Bool
  keys : Std.Usize
  keepers : Std.Usize
  masks : Std.Usize
  «at» : Std.Usize
  «end» : Std.Usize
  len : Std.Usize

/-- [frazil_robust::coordinator::Answer]
    Source: 'frazil-robust/src/coordinator.rs' -/
structure coordinator.Answer where
  «from» : Std.Usize
  number : Std.U64
  bytes : alloc.vec.Vec Std.U8

/-- [frazil_robust::watch::Next]
    Source: 'frazil-robust/src/watch.rs' -/
inductive watch.Next where
| Send : Std.U8 → Std.U32 → alloc.vec.Vec (alloc.vec.Vec Std.U8) → watch.Next
| After :
  alloc.vec.Vec (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) →
  Std.U8 →
  Std.U32 →
  alloc.vec.Vec (alloc.vec.Vec Std.U8) →
  watch.Next
| Done : watch.Stored → alloc.vec.Vec Std.U8 → watch.Next
| Accounts :
  alloc.vec.Vec (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) →
  watch.Inquiry →
  watch.Next
| End : Std.U32 → Std.U32 → watch.Next
def _root_.frazil_robust.watch.Next.read_discriminant (x : watch.Next) : Std.Isize :=
  match x with
  | watch.Next.Send .. => 0#isize
  | watch.Next.After .. => 1#isize
  | watch.Next.Done .. => 2#isize
  | watch.Next.Accounts .. => 3#isize
  | watch.Next.End .. => 4#isize
instance watch.Next.discriminant : Discriminant (watch.Next) Std.Isize := ⟨watch.Next.read_discriminant⟩

/-- [frazil_robust::watch::Reading]
    Source: 'frazil-robust/src/watch.rs' -/
structure watch.Reading where
  «from» : alloc.vec.Vec Std.Usize
  leaves : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))
  bad : Std.U32

/-- [frazil_robust::watch::Members]
    Source: 'frazil-robust/src/watch.rs' -/
structure watch.Members where
  terms : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)
  opened : alloc.vec.Vec audit.Opening

/-- [frazil_robust::keygen::Keygen]
    Source: 'frazil-robust/src/keygen.rs' -/
@[reducible]
def _root_.frazil_robust.keygen.Keygen := frazil.keygen.Keygen

/-- [frazil_robust::list::Body]
    Source: 'frazil-robust/src/list.rs' -/
structure list.Body where
  chain : Array Std.U8 64#usize
  accept : Array Std.U8 32#usize
  terms : alloc.vec.Vec seed_engine.k.K
  places : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  asked : alloc.vec.Vec (Array Std.U8 32#usize)
  proved : Bool

/-- [frazil_robust::list::List]
    Source: 'frazil-robust/src/list.rs' -/
structure list.List where
  coin : frazil.view.Name
  positions : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)
  held : Bool
  born : Std.U64
  story : frazil_robust.story.Story
  mu : Array Std.U8 64#usize
  chain : Array Std.U8 64#usize
  points : alloc.vec.Vec seed_engine.k.K
  picks : alloc.vec.Vec moulin_core.pick.Pick
  numbers : alloc.vec.Vec Std.U64
  bodies : alloc.vec.Vec list.Body
  sent : Array frazil_robust.story.Open 5#usize
  quarrel : Option (frazil_robust.story.Quarrel × frazil_robust.story.Open)
  signed : Std.U64

/-- [frazil_robust::list::Seeds]
    Source: 'frazil-robust/src/list.rs' -/
structure list.Seeds where
  points : alloc.vec.Vec seed_engine.k.K
  own : Array seed_engine.k.K 2#usize
  blinds : alloc.vec.Vec seed_engine.large.Six
  own_key : seed_engine.large.Six

/-- [frazil_robust::list::Pass]
    Source: 'frazil-robust/src/list.rs' -/
structure list.Pass where
  over_k : alloc.vec.Vec frazil.sources.Want
  over_p : alloc.vec.Vec frazil.sources.Want
  these : alloc.vec.Vec Std.Usize

/-- [frazil_robust::party::Approval]
    Source: 'frazil-robust/src/party.rs' -/
structure party.Approval where
  key : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))
  mu : Array Std.U8 64#usize

/-- [frazil_robust::party::Used]
    Source: 'frazil-robust/src/party.rs' -/
structure party.Used where
  batches : Std.U64
  attempts : Std.U64
  lists : Std.U64
  served : Std.U64

/-- [frazil_robust::party::Party]
    Source: 'frazil-robust/src/party.rs' -/
structure party.Party where
  holder : frazil_robust.holder.Holder
  salt : Option seed_engine.name.Salt
  ahead : Option frazil_robust.ahead.Ahead
  stock : frazil_robust.stock.Stock
  lists : alloc.vec.Vec list.List
  used : party.Used
  last : (Std.U64 × (Array Std.U8 64#usize) × (core.result.Result
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) seed_engine.Abort) × (Option
    Std.U64))

end frazil_robust
