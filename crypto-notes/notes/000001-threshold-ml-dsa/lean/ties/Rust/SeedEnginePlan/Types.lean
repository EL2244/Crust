-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::pads::Class]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[discriminant isize]
inductive firm.pads.Class where
| Bits : firm.pads.Class
| Long : firm.pads.Class
| Short : firm.pads.Class
| Wide : firm.pads.Class
| Large : firm.pads.Class

/-- [seed_engine::firm::words::Ask]
    Source: 'seed-engine/src/firm/words.rs' -/
structure firm.words.Ask where
  «class» : firm.pads.Class
  count : Std.Usize
  slots : (Std.Usize × Std.Usize)

/-- [seed_engine::store::Data]
    Source: 'seed-engine/src/store.rs' -/
@[discriminant isize]
inductive store.Data where
| None : store.Data
| Words : alloc.vec.Vec Std.U64 → store.Data
| Residues : alloc.vec.Vec Std.U32 → store.Data
| K : alloc.vec.Vec k.K → store.Data
| F : alloc.vec.Vec fq.F → store.Data
| Wide : alloc.vec.Vec Std.U64 → store.Data
| L : alloc.vec.Vec lam.Lam → store.Data
| Six : alloc.vec.Vec prime.Six → store.Data
| P : alloc.vec.Vec fp.P → store.Data
| Large : alloc.vec.Vec large.Six → store.Data

/-- [seed_engine::program::Parties]
    Source: 'seed-engine/src/program.rs' -/
structure program.Parties where
  preparers : Std.U32
  outsiders : Std.U32
  wide : Std.U32
  narrow : Std.U32
  folds : Bool

/-- [seed_engine::program::Place]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Place := Std.Usize

/-- [seed_engine::program::Wire]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Wire := Std.Usize

/-- [seed_engine::program::Alone]
    Source: 'seed-engine/src/program.rs' -/
structure program.Alone where
  small : alloc.vec.Vec Std.Usize
  whole : alloc.vec.Vec Std.Usize
  mask : program.Wire
  opens : program.Place
  blinds : program.Wire
  common : program.Wire

/-- [seed_engine::program::Ring]
    Source: 'seed-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Ring where
| Bit : program.Ring
| Residue : program.Ring
| K : program.Ring
| F : program.Ring
| Z : Std.Usize → program.Ring
| L : Std.Usize → program.Ring
| P : program.Ring
| Six : program.Ring
| Short : program.Ring
| P26 : program.Ring
| Large : program.Ring
| Large6 : program.Ring

/-- [seed_engine::program::Folds]
    Source: 'seed-engine/src/program.rs' -/
structure program.Folds where
  ring : program.Ring
  small : alloc.vec.Vec Std.Usize
  whole : alloc.vec.Vec Std.Usize
  weighed : Std.Usize
  blocks : alloc.vec.Vec Std.Usize
  levels : alloc.vec.Vec program.Place
  split : Bool
  last : Option (program.Wire × program.Place)
  tested : Std.Usize
  blinds : program.Wire
  further : alloc.vec.Vec program.Wire
  by_slot : alloc.vec.Vec program.Alone
  alone : Bool

/-- [seed_engine::program::Sums]
    Source: 'seed-engine/src/program.rs' -/
structure program.Sums where
  modulus : Std.Usize
  nu : program.Wire
  nu_bits : program.Wire
  gaps : program.Place
  quotients : program.Wire

/-- [seed_engine::program::Dealer]
    Source: 'seed-engine/src/program.rs' -/
structure program.Dealer where
  owner : Std.Usize
  numbers : alloc.vec.Vec Std.Usize
  sums : alloc.vec.Vec program.Sums
  depth : Std.Usize
  list : program.Place
  left : program.Wire
  right : program.Wire
  claims : program.Wire
  last : program.Wire

/-- [seed_engine::program::Link]
    Source: 'seed-engine/src/program.rs' -/
structure program.Link where
  after : Std.Usize
  coins : Array program.Place 2#usize
  dealers : alloc.vec.Vec program.Dealer

/-- [seed_engine::program::Tie]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Tie := Std.Usize

/-- [seed_engine::program::Factors]
    Source: 'seed-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Factors where
| Direct : program.Tie → Std.U32 → program.Factors
| Given : Std.Usize → program.Factors

/-- [seed_engine::program::Numbers]
    Source: 'seed-engine/src/program.rs' -/
structure program.Numbers where
  owner : Std.Usize
  count : Std.Usize
  bits : alloc.vec.Vec (program.Wire × Std.U32)
  factors : program.Factors
  modulus : Std.Usize

/-- [seed_engine::program::Form]
    Source: 'seed-engine/src/program.rs' -/
structure program.Form where
  products : alloc.vec.Vec (program.Wire × program.Wire)
  linear : Option program.Wire
  star : Option (program.Wire × program.Wire)

/-- [seed_engine::program::View]
    Source: 'seed-engine/src/program.rs' -/
structure program.View where
  wire : program.Wire
  start : Std.Isize
  row : Std.Isize
  step : Std.Isize

/-- [seed_engine::program::Dot]
    Source: 'seed-engine/src/program.rs' -/
structure program.Dot where
  left : program.View
  right : program.View
  outer : Std.Usize
  rows : Std.Usize
  cols : Std.Usize
  inner : Std.Usize

/-- [seed_engine::program::Public]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Public := Std.Usize

/-- [seed_engine::program::Line]
    Source: 'seed-engine/src/program.rs' -/
structure program.Line where
  ring : program.Ring
  count : Std.Usize
  form : program.Form
  wire : Option program.Wire
  «public» : Option program.Public
  slot : Option Std.Usize
  rule : Std.U64
  dot : Option program.Dot
  parts : alloc.vec.Vec program.Wire
  «name» : Std.Usize

/-- [seed_engine::program::Shown]
    Source: 'seed-engine/src/program.rs' -/
structure program.Shown where
  ring : program.Ring
  count : Std.Usize
  ready : Std.Usize
  given : Bool

/-- [seed_engine::program::Cut]
    Source: 'seed-engine/src/program.rs' -/
structure program.Cut where
  group : Std.Usize
  bits : Std.Usize
  kept : Std.Usize
  offset : Std.U32

/-- [seed_engine::program::Kind]
    Source: 'seed-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Kind where
| Input : Std.Usize → program.Kind
| Note : Std.Usize → program.Kind
| Kept : program.Kind
| Open : program.Kind
| Loose : Std.Usize → program.Kind
| Sum : program.Kind
| Cut : program.Cut → program.Kind

/-- [seed_engine::program::Step]
    Source: 'seed-engine/src/program.rs' -/
structure program.Step where
  round : Std.Usize
  kind : program.Kind
  ring : program.Ring
  count : Std.Usize
  senders : Std.U32
  form : Option program.Form
  mask : Option program.Wire
  out : Option program.Wire
  «public» : Option program.Public
  voids : Option program.Public
  packed : Option Std.Usize
  read : Bool
  slot : Std.Usize
  dot : Option program.Dot
  inner : Option program.Dot
  parts : alloc.vec.Vec program.Wire
  also : alloc.vec.Vec (program.Wire × program.Wire)
  unseen : Std.U32
  part : Std.Usize

/-- [seed_engine::program::Picks]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Picks := program.Public

/-- [seed_engine::program::Op]
    Source: 'seed-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Op where
| Drawn : Std.Usize → Std.Usize → program.Op
| Second : Std.Usize → Std.Usize → program.Op
| Low : program.Wire → program.Op
| Sum : alloc.vec.Vec program.Wire → Bool → program.Op
| Given : program.Op
| OfSet : Std.U32 → program.Op
| Shown : program.Op
| Xor : program.Wire → program.Wire → program.Op
| Not : program.Wire → program.Op
| And : program.Wire → program.Public → program.Op
| Flip : program.Wire → program.Public → program.Op
| Concat : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize) → program.Op
| Pick : alloc.vec.Vec program.Wire → program.Picks → program.Op
| Zero : program.Op

/-- [seed_engine::program::Node]
    Source: 'seed-engine/src/program.rs' -/
structure program.Node where
  ring : program.Ring
  count : Std.Usize
  ready : Std.Usize
  known : Std.U32
  output : Bool
  slot : Std.Usize
  sealed : Bool
  op : program.Op

/-- [seed_engine::program::Unit]
    Source: 'seed-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Unit where
| Word : program.Unit
| String : program.Unit
| Number : Std.Usize → program.Unit
| Up : program.Unit
| Prime : program.Unit
| Down : program.Unit
| Small : program.Unit
| Short : program.Unit
| Large : program.Unit

/-- [seed_engine::program::Family]
    Source: 'seed-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Family where
| All : program.Family
| Known : Std.Usize → Std.U32 → program.Family
| One : Std.U32 → program.Family

/-- [seed_engine::program::Region]
    Source: 'seed-engine/src/program.rs' -/
structure program.Region where
  stream : program.Use
  family : program.Family
  unit : program.Unit
  slot : Std.Usize
  also : Std.U32
  «name» : (Std.Usize × Std.Usize)
  copy : Option Std.Usize
  apart : Bool
  len : Std.Usize
  start : Std.Usize

/-- [seed_engine::program::sealed::Seals]
    Source: 'seed-engine/src/program/sealed.rs' -/
structure program.sealed.Seals where
  guards : Std.U32
  lean : Bool
  forced : alloc.vec.Vec Std.Usize
  on : Bool

/-- [seed_engine::program::runs::Checked]
    Source: 'seed-engine/src/program/runs.rs' -/
structure program.runs.Checked where
  «name» : Std.Usize
  folds : alloc.vec.Vec program.Folds
  verdict : Std.Usize
  regions : (Std.Usize × Std.Usize)
  wires : (Std.Usize × Std.Usize)
  rule : Std.U64

/-- [seed_engine::program::firm::Summed]
    Source: 'seed-engine/src/program/firm.rs' -/
structure program.firm.Summed where
  tie : program.Tie
  place : program.Place
  mu : program.Wire

/-- [seed_engine::program::firm::Last]
    Source: 'seed-engine/src/program/firm.rs' -/
structure program.firm.Last where
  slot : Std.Usize
  mask : program.Wire
  place : program.Place
  blind : program.Wire

/-- [seed_engine::program::firm::Test]
    Source: 'seed-engine/src/program/firm.rs' -/
structure program.firm.Test where
  ring : program.Ring
  small : alloc.vec.Vec Std.Usize
  whole : alloc.vec.Vec Std.Usize
  weighed : Std.Usize
  blocks : alloc.vec.Vec Std.Usize
  split : Bool
  levels : alloc.vec.Vec program.Place
  lasts : alloc.vec.Vec program.firm.Last
  rows : alloc.vec.Vec (Option program.Wire)
  gap : alloc.vec.Vec (Option program.Wire)

/-- [seed_engine::program::firm::Tallied]
    Source: 'seed-engine/src/program/firm.rs' -/
structure program.firm.Tallied where
  «name» : Std.Usize
  tests : alloc.vec.Vec program.firm.Test
  commit : Std.Usize
  regions : (Std.Usize × Std.Usize)
  wires : (Std.Usize × Std.Usize)
  rule : Std.U64

/-- [seed_engine::program::firm::Firm]
    Source: 'seed-engine/src/program/firm.rs' -/
structure program.firm.Firm where
  span : Std.Usize
  tallies : alloc.vec.Vec program.firm.Tallied
  audit : Bool
  bare : alloc.vec.Vec program.Place
  locks : alloc.vec.Vec program.Place
  summed : alloc.vec.Vec program.firm.Summed
  owners : alloc.vec.Vec (Std.Usize × Std.Usize)
  wide : Std.Usize
  appended : (Std.Usize × Std.Usize)

/-- [seed_engine::program::Plan]
    Source: 'seed-engine/src/program.rs' -/
structure program.Plan where
  terms : keys.Terms
  parties : program.Parties
  nodes : alloc.vec.Vec program.Node
  steps : alloc.vec.Vec program.Step
  publics : alloc.vec.Vec program.Shown
  lines : alloc.vec.Vec program.Line
  regions : alloc.vec.Vec program.Region
  ties : alloc.vec.Vec (alloc.vec.Vec program.Wire)
  numbers : alloc.vec.Vec program.Numbers
  factors : alloc.vec.Vec Std.Usize
  factors_ready : Std.Usize
  own_wires : Std.Usize
  link : Option program.Link
  weighed : Std.Usize
  folds : alloc.vec.Vec program.Folds
  run : Bool
  checks : alloc.vec.Vec program.runs.Checked
  covered : Bool
  rounds : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  firm : Option program.firm.Firm
  seals : Option program.sealed.Seals

/-- [seed_engine::program::audit::Taken]
    Source: 'seed-engine/src/program/audit.rs' -/
structure program.audit.Taken where
  wires : alloc.vec.Vec (program.Wire × program.Wire)
  publics : alloc.vec.Vec (program.Public × program.Public)

/-- [seed_engine::program::Check]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Check := Std.Usize

/-- [seed_engine::program::firm::Draft]
    Source: 'seed-engine/src/program/firm.rs' -/
structure program.firm.Draft where
  ring : program.Ring
  small : alloc.vec.Vec Std.Usize
  whole : alloc.vec.Vec Std.Usize
  blocks : alloc.vec.Vec Std.Usize
  split : Bool
  single : Std.Usize
  stands : Std.Usize

/-- [seed_engine::program::firm::Carry]
    Source: 'seed-engine/src/program/firm.rs' -/
@[discriminant isize]
inductive program.firm.Carry where
| Packed :
  alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize) →
  program.firm.Carry
| Plain : Std.Usize → program.firm.Carry
| Bare : Std.Usize → program.firm.Carry
| List : Std.Usize → program.firm.Carry

/-- [seed_engine::program::firm::Load]
    Source: 'seed-engine/src/program/firm.rs' -/
structure program.firm.Load where
  carry : program.firm.Carry
  ring : program.Ring
  senders : Std.U32
  ask : firm.words.Ask
  word : Option Std.Usize
  bytes : Std.Usize

/-- [seed_engine::program::runs::Ahead]
    Source: 'seed-engine/src/program/runs.rs' -/
structure program.runs.Ahead where
  place : Std.Usize
  dot : program.Dot
  inner : program.Dot
  linear : program.Wire
  «name» : Std.Usize
  kept : Bool
  rule : Std.U64

/-- [seed_engine::program::runs::Growth]
    Source: 'seed-engine/src/program/runs.rs' -/
structure program.runs.Growth where
  fixed : Bool
  covered : alloc.vec.Vec Bool
  steps : Std.Usize
  nodes : Std.Usize
  regions : Std.Usize
  ahead : alloc.vec.Vec program.runs.Ahead
  tagged : (Std.Usize × Std.Usize × Std.Usize)
  tallies : Std.Usize
  without : Std.U64

/-- [seed_engine::program::Modulus]
    Source: 'seed-engine/src/program.rs' -/
structure program.Modulus where
  ring : program.Ring
  check : program.Ring
  value : Std.U32
  sums : Std.Usize
  bits : Std.Usize
  quotient : Std.Usize

/-- [seed_engine::program::Program]
    Source: 'seed-engine/src/program.rs' -/
structure program.Program where
  plan : program.Plan
  slot : Std.Usize
  follows : Bool
  packs : Bool
  «name» : (Std.Usize × Std.Usize)
  growth : program.runs.Growth
  wide : Option Std.Usize
  hides : Bool
  refused : Bool

/-- [seed_engine::store::Store]
    Source: 'seed-engine/src/store.rs' -/
structure store.Store where
  points : alloc.vec.Vec store.Data
  values : alloc.vec.Vec store.Data
  publics : alloc.vec.Vec store.Data
  handed : alloc.vec.Vec store.Data
  stars : alloc.vec.Vec ((program.Wire × program.Wire) × store.Data)

/-- [seed_engine::terms::dot::Laid]
    Source: 'seed-engine/src/terms/dot.rs' -/
structure terms.dot.Laid where
  words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  «at» : alloc.vec.Vec (Option Std.Usize)

/-- [seed_engine::terms::Weight]
    Source: 'seed-engine/src/terms.rs' -/
structure terms.Weight where
  panel : Std.U32
  slot : Std.Usize
  m : Std.Usize
  row : Std.U32
  k : seed_engine.k.K
  residue : Std.U32
  ring : Array Std.U64 8#usize
  prime : Std.U64
  short : Std.U32
  _fill : Array Std.U64 3#usize

end seed_engine
