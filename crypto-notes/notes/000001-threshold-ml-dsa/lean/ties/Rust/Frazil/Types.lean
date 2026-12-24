-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.SeedEngine.Funs
import Rust.MoulinCore.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

/-- [frazil::sealed::Guards]
    Source: 'frazil/src/sealed.rs' -/
@[discriminant isize]
inductive sealed.Guards where
| None : sealed.Guards
| All : sealed.Guards
| Signers : Std.U32 → sealed.Guards

/-- [frazil::profile::Seeds]
    Source: 'frazil/src/profile.rs' -/
@[discriminant isize]
inductive profile.Seeds where
| All : profile.Seeds
| Covering : profile.Seeds
| Signers : profile.Seeds

/-- [frazil::profile::Row]
    Source: 'frazil/src/profile.rs' -/
@[discriminant isize]
inductive profile.Row where
| Three : profile.Row
| Two : profile.Row
| Small : profile.Row

/-- [frazil::profile::Form]
    Source: 'frazil/src/profile.rs' -/
@[discriminant isize]
inductive profile.Form where
| Three : profile.Form
| Two : profile.Form

/-- [frazil::profile::Profile]
    Source: 'frazil/src/profile.rs' -/
structure profile.Profile where
  form : profile.Form
  t : Std.Usize
  n : Std.Usize
  f : Std.Usize
  slots : Std.Usize
  panels : Array Std.Usize 2#usize
  digits : Std.Usize
  row : profile.Row
  last : Std.U32
  level : Std.U64
  late : Bool
  seeds : profile.Seeds
  cheaters : Std.Usize
  signers : Std.U32
  firm : Bool
  guards : sealed.Guards
  levers : Std.U8

/-- [frazil::key::Group]
    Source: 'frazil/src/key.rs' -/
structure key.Group where
  profile : frazil.profile.Profile
  holders : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  t : Array (Array Std.U32 256#usize) 6#usize
  a : mldsa.ring.Matrix
  tr : Array Std.U8 64#usize

/-- [frazil::key::Share]
    Source: 'frazil/src/key.rs' -/
structure key.Share where
  group : key.Group
  me : Std.Usize
  own : Array Std.U8 32#usize
  lanes : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  ring : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  gamma : alloc.vec.Vec Std.U64
  keys : Array Std.U8 64#usize

/-- [frazil::items::Nonce]
    Source: 'frazil/src/items.rs' -/
structure items.Nonce where
  slot : Std.Usize
  x : Array (alloc.vec.Vec Std.U64) 2#usize
  mask : alloc.vec.Vec Std.U32
  own : alloc.vec.Vec Std.U32
  seed : Option (Array Std.U8 64#usize)

/-- [frazil::draw::Modulus]
    Source: 'frazil/src/draw.rs' -/
structure draw.Modulus where
  m : Std.U64
  room : Std.U64
  shift : Std.U32
  «over» : Std.U64

/-- [frazil::draw::OverRing]
    Source: 'frazil/src/draw.rs' -/
structure draw.OverRing where
  half : Std.Usize
  low : alloc.vec.Vec (Array Std.U64 8#usize)
  high : alloc.vec.Vec (Array (Array Std.U32 8#usize) 8#usize)

/-- [frazil::draw::OverM]
    Source: 'frazil/src/draw.rs' -/
structure draw.OverM where
  half : Std.Usize
  low : alloc.vec.Vec Std.U64
  high : alloc.vec.Vec Std.U64
  m : draw.Modulus

/-- [frazil::draw::OfAttempt]
    Source: 'frazil/src/draw.rs' -/
structure draw.OfAttempt where
  mask : alloc.vec.Vec Std.U32
  packed : alloc.vec.Vec Std.U32
  u : alloc.vec.Vec Std.U64
  gamma : alloc.vec.Vec Std.U64
  scaled : alloc.vec.Vec Std.U64
  labels : alloc.vec.Vec Std.U32
  own : alloc.vec.Vec Std.U32

/-- [frazil::draw::Drawn]
    Source: 'frazil/src/draw.rs' -/
structure draw.Drawn where
  attempts : alloc.vec.Vec draw.OfAttempt
  r : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  masks : alloc.vec.Vec Std.U64
  scaled : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  steps : alloc.vec.Vec Std.U32
  own_step : alloc.vec.Vec Std.U32

/-- [frazil::draw::Weights]
    Source: 'frazil/src/draw.rs' -/
structure draw.Weights where
  ring : Array Std.U32 8#usize
  q : Array Std.U32 16#usize
  p : Std.U64
  m : Std.U64
  halves : Array Std.U64 4#usize

/-- [frazil::sources::OverP]
    Source: 'frazil/src/sources.rs' -/
structure sources.OverP where
  half : Std.Usize
  parts : Array (alloc.vec.Vec Std.U64) 2#usize

/-- [frazil::sources::OverQ]
    Source: 'frazil/src/sources.rs' -/
structure sources.OverQ where
  half : Std.Usize
  parts : Array (alloc.vec.Vec Std.U32) 2#usize

/-- [frazil::draw::Over]
    Source: 'frazil/src/draw.rs' -/
structure draw.Over where
  q : alloc.vec.Vec sources.OverQ
  factors : alloc.vec.Vec Std.U32
  p : sources.OverP
  m : Option draw.OverM

/-- [frazil::draw::Labels]
    Source: 'frazil/src/draw.rs' -/
structure draw.Labels where
  points : alloc.vec.Vec Std.U128
  own : alloc.vec.Vec Std.U128

/-- [frazil::draw::Sums]
    Source: 'frazil/src/draw.rs' -/
structure draw.Sums where
  first : Std.Usize
  garblers : alloc.vec.Vec Std.Usize
  mask : alloc.vec.Vec Std.U64
  packed : alloc.vec.Vec Std.U64
  ring : alloc.vec.Vec Std.U32
  low : alloc.vec.Vec Std.U64
  high : alloc.vec.Vec Std.U64
  gamma : alloc.vec.Vec Std.U128
  scaled : alloc.vec.Vec Std.U128
  labels : draw.Labels

/-- [frazil::draw::Kits]
    Source: 'frazil/src/draw.rs' -/
structure draw.Kits where
  firsts : alloc.vec.Vec Std.Usize
  masks : alloc.vec.Vec Std.U128
  scaled : alloc.vec.Vec (Array Std.U32 8#usize)

/-- [frazil::draw::Slot]
    Source: 'frazil/src/draw.rs' -/
structure draw.Slot where
  «over» : draw.OverRing
  sums : alloc.vec.Vec draw.Sums
  kits : draw.Kits
  owners : Std.Usize
  runs : alloc.vec.Vec (Std.Usize × Std.Usize)
  words : alloc.vec.Vec Std.U64

/-- [frazil::items::Order]
    Source: 'frazil/src/items.rs' -/
structure items.Order where
  attempts : Std.Usize
  kits : Std.Usize
  coins : Std.Usize
  short : Bool
  turn : Std.Usize

/-- [frazil::draw::Task]
    Source: 'frazil/src/draw.rs' -/
structure draw.Task where
  p : profile.Profile
  me : Std.Usize
  pieces : seed_engine.pieces.Pieces
  fair : Bool
  half : Std.Usize
  blocks : Std.Usize
  m : draw.Modulus
  large : draw.Modulus
  «over» : draw.Over
  x : alloc.vec.Vec (Array Std.U32 2#usize)

/-- [frazil::fixed::Names]
    Source: 'frazil/src/fixed.rs' -/
structure fixed.Names where
  signers : Std.U32
  setup : Array Std.U8 64#usize
  last : Array Std.U8 64#usize

/-- [frazil::fixed::Moved]
    Source: 'frazil/src/fixed.rs' -/
structure fixed.Moved where
  names : fixed.Names
  lanes : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  gamma : alloc.vec.Vec Std.U64
  digest : Array Std.U8 64#usize

/-- [frazil::small::Modulus]
    Source: 'frazil/src/small.rs' -/
structure small.Modulus where
  m : Std.U64
  «over» : Std.U64

/-- [frazil::garble::Walk]
    Source: 'frazil/src/garble.rs' -/
structure garble.Walk where
  whole : small.Modulus
  primes : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64)
  last : (small.Modulus × Std.Usize)
  arcs : alloc.vec.Vec Std.Usize
  rows : alloc.vec.Vec (Option Std.Usize)
  cells : Std.Usize

/-- [frazil::garble::Name]
    Source: 'frazil/src/garble.rs' -/
structure garble.Name where
  kid : Array Std.U8 64#usize
  batch : Array Std.U8 64#usize
  index : Std.Usize

/-- [frazil::sources::Want]
    Source: 'frazil/src/sources.rs' -/
structure sources.Want where
  block : Std.Usize
  slot : Std.Usize
  owner : Std.U32

/-- [frazil::items::Kit]
    Source: 'frazil/src/items.rs' -/
structure items.Kit where
  slot : Std.Usize
  mask : Std.U64
  bits : alloc.vec.Vec Std.U8

/-- [frazil::items::Attempt]
    Source: 'frazil/src/items.rs' -/
structure items.Attempt where
  packed : alloc.vec.Vec Std.U32
  u : alloc.vec.Vec Std.U64
  gamma : alloc.vec.Vec Std.U64
  labels : alloc.vec.Vec Std.U32

/-- [frazil::items::Made]
    Source: 'frazil/src/items.rs' -/
structure items.Made where
  order : items.Order
  rid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize
  nonces : alloc.vec.Vec items.Nonce
  attempts : alloc.vec.Vec items.Attempt
  kits : alloc.vec.Vec items.Kit
  steps : alloc.vec.Vec Std.U32
  own_step : alloc.vec.Vec Std.U32

/-- [frazil::sources::Expanded]
    Source: 'frazil/src/sources.rs' -/
structure sources.Expanded where
  k : alloc.vec.Vec seed_engine.k.K
  own_k : alloc.vec.Vec seed_engine.k.K
  p : alloc.vec.Vec seed_engine.large.Six
  own_p : alloc.vec.Vec seed_engine.large.Six

/-- [frazil::sources::OverE]
    Source: 'frazil/src/sources.rs' -/
structure sources.OverE where
  half : Std.Usize
  parts : Array (alloc.vec.Vec Std.U8) 2#usize
  product : alloc.vec.Vec (Array Std.U8 256#usize)

/-- [frazil::sources::Rows]
    Source: 'frazil/src/sources.rs' -/
structure sources.Rows where
  groups : alloc.vec.Vec Std.Usize
  small : alloc.vec.Vec sources.OverE
  weights : alloc.vec.Vec Std.U8
  halves : Std.Usize
  row : Std.Usize
  sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64)

/-- [frazil::garble::Left]
    Source: 'frazil/src/garble.rs' -/
structure garble.Left where
  garblers : Std.U32
  garbled : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  rows : alloc.vec.Vec Std.U8

/-- [frazil::garble::Answer]
    Source: 'frazil/src/garble.rs' -/
structure garble.Answer where
  signers : Std.U32
  garblers : Std.U32
  v : Std.U64

/-- [frazil::keygen::moved::Masks]
    Source: 'frazil/src/keygen/moved.rs' -/
structure keygen.moved.Masks where
  large : alloc.vec.Vec Std.U64
  long : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  ring : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [frazil::keygen::moved::Weights]
    Source: 'frazil/src/keygen/moved.rs' -/
structure keygen.moved.Weights where
  p : sources.OverP
  q : alloc.vec.Vec sources.OverQ
  ring : alloc.vec.Vec draw.OverRing
  m : Std.Usize

/-- [frazil::keygen::moved::Sums]
    Source: 'frazil/src/keygen/moved.rs' -/
structure keygen.moved.Sums where
  words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  x : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U32 256#usize)
    8#usize))
  w : alloc.vec.Vec (Array Std.U32 8#usize)
  wide : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  narrow : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  large : alloc.vec.Vec Std.U64

/-- [frazil::keygen::tree::Tree]
    Source: 'frazil/src/keygen/tree.rs' -/
structure keygen.tree.Tree where
  width : Std.Usize
  nodes : alloc.vec.Vec (Array Std.U64 2#usize)

/-- [frazil::keygen::tree::Forms]
    Source: 'frazil/src/keygen/tree.rs' -/
structure keygen.tree.Forms where
  left : alloc.vec.Vec Std.U64
  right : alloc.vec.Vec Std.U64
  linear : alloc.vec.Vec Std.U64

/-- [frazil::sealed::Own]
    Source: 'frazil/src/sealed.rs' -/
structure sealed.Own where
  digest : Array Std.U8 64#usize
  key : Array Std.U8 32#usize

/-- [frazil::list::Signer]
    Source: 'frazil/src/list.rs' -/
structure list.Signer where
  share : key.Share
  keys : seed_engine.keys.Keys
  layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  table : moulin_core.pick.OffsetTable
  turns : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  second : Option (seed_engine.keys.Keys × fixed.Moved)
  without : (Std.U64 × Std.U64)
  sealed : Option frazil.sealed.Own

/-- [frazil::view::Name]
    Source: 'frazil/src/view.rs' -/
structure view.Name where
  batch : Array Std.U8 64#usize
  index : Std.Usize

/-- [frazil::list::List]
    Source: 'frazil/src/list.rs' -/
structure list.List where
  coin : view.Name
  positions : alloc.vec.Vec (view.Name × view.Name)
  signers : Std.U32
  mu : Array Std.U8 64#usize
  first : Array Std.U8 64#usize
  d : Array Std.U8 64#usize
  steps : Std.Usize
  chain : Array Std.U8 64#usize
  points : alloc.vec.Vec seed_engine.k.K
  shown : alloc.vec.Vec Std.U8
  picks : alloc.vec.Vec moulin_core.pick.Pick
  numbers : alloc.vec.Vec Std.U64
  accept : alloc.vec.Vec (Array Std.U8 64#usize)
  unapproved : Bool
  own : seed_engine.k.K
  index : Bool
  rests : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [frazil::list::Waiting]
    Source: 'frazil/src/list.rs' -/
structure list.Waiting where
  list : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  signers : Std.U32
  coin : view.Name

/-- [frazil::list::Seeds]
    Source: 'frazil/src/list.rs' -/
structure list.Seeds where
  points : alloc.vec.Vec seed_engine.k.K
  own : Array seed_engine.k.K 2#usize
  blinds : alloc.vec.Vec seed_engine.large.Six
  own_key : seed_engine.large.Six

/-- [frazil::list::Pass]
    Source: 'frazil/src/list.rs' -/
structure list.Pass where
  over_k : alloc.vec.Vec sources.Want
  over_p : alloc.vec.Vec sources.Want
  these : alloc.vec.Vec Std.Usize

/-- [frazil::stock::Mark]
    Source: 'frazil/src/stock.rs' -/
@[discriminant isize]
inductive stock.Mark where
| Sent : stock.Mark
| Free : stock.Mark
| Listed : stock.Mark
| Masked : stock.Mark

/-- [frazil::stock::Ready]
    Source: 'frazil/src/stock.rs' -/
structure stock.Ready where
  data : items.Attempt
  kit : Option items.Kit
  keys : Array (Array Std.U8 64#usize) 2#usize
  w : alloc.vec.Vec Std.U16
  d : Array Std.U8 64#usize
  mark : stock.Mark

/-- [frazil::stock::Held]
    Source: 'frazil/src/stock.rs' -/
structure stock.Held where
  digest : Array Std.U8 64#usize
  rid : Array Std.U8 64#usize
  turn : Std.Usize
  attempts : alloc.vec.Vec (Option stock.Ready)
  kits : alloc.vec.Vec (Option (items.Kit × stock.Mark))
  coins : alloc.vec.Vec Bool
  steps : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  signers : Std.U32

/-- [frazil::stock::Stock]
    Source: 'frazil/src/stock.rs' -/
@[reducible]
def _root_.frazil.stock.Stock := alloc.vec.Vec stock.Held

/-- [frazil::view::Picked]
    Source: 'frazil/src/view.rs' -/
structure view.Picked where
  shift : alloc.vec.Vec Std.U32
  pick : moulin_core.pick.Pick

/-- [frazil::tables::Table]
    Source: 'frazil/src/tables.rs' -/
structure tables.Table where
  bits : Std.Usize
  cells : alloc.vec.Vec (Std.U64 × Std.U8)

/-- [frazil::tables::Constants]
    Source: 'frazil/src/tables.rs' -/
structure tables.Constants where
  rows : Array (alloc.vec.Vec Std.U8) 2#usize
  cells : Array tables.Table 2#usize
  digits : alloc.vec.Vec tables.Table
  top : tables.Table

/-- [frazil::tables::levers::Deeper]
    Source: 'frazil/src/tables/levers.rs' -/
structure tables.levers.Deeper where
  own : alloc.vec.Vec Std.U8
  halves : alloc.vec.Vec Std.U8
  deep : alloc.vec.Vec Std.U8
  cells : tables.Table

/-- Trait declaration: [frazil::tables::Gates]
    Source: 'frazil/src/tables.rs' -/
structure tables.Gates (Self : Type) (Self_Bits : Type) where
  coremarkerCopyInst : core.marker.Copy Self_Bits
  sum : Self → Slice Self_Bits → Bool → Result (Self_Bits × Self)
  keep : Self → alloc.vec.Vec (Self_Bits × Self_Bits) → Option Self_Bits →
    Result (Self_Bits × Self)
  last : Self → alloc.vec.Vec (Self_Bits × Self_Bits) → Option Self_Bits →
    Result (Self_Bits × Self)

/-- Trait declaration: [frazil::tables::levers::Lanes]
    Source: 'frazil/src/tables/levers.rs' -/
structure tables.levers.Lanes (Self : Type) (Self_Shown : Type)
  (Self_Clause0_Bits : Type) where
  GatesInst : tables.Gates Self Self_Clause0_Bits
  coremarkerCopyInst : core.marker.Copy Self_Shown
  join : Self → Slice (Self_Clause0_Bits × Std.Usize × Std.Usize) → Result
    (Self_Clause0_Bits × Self)
  «open» : Self → Self_Clause0_Bits → Result (Self_Shown × Self)
  times : Self → Self_Clause0_Bits → Self_Shown → Result (Self_Clause0_Bits ×
    Self)

/-- [frazil::tables::Value]
    Source: 'frazil/src/tables.rs' -/
@[discriminant isize]
inductive tables.Value (B : Type) where
| Fixed : Bool → tables.Value B
| Bits : B → tables.Value B

/-- [frazil::tables::Terms]
    Source: 'frazil/src/tables.rs' -/
structure tables.Terms (B : Type) where
  products : alloc.vec.Vec (B × B)
  linear : alloc.vec.Vec B
  one : Bool

end frazil
