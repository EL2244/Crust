-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Clmul.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

/-- Trait declaration: [seed_engine::ext::Sink]
    Source: 'seed-engine/src/ext.rs' -/
structure ext.Sink (Self : Type) where
  take : Self → Std.Usize → Slice Std.U8 → Result Self

/-- [seed_engine::family::Family]
    Source: 'seed-engine/src/family.rs' -/
structure family.Family where
  n : Std.Usize
  f : Std.Usize
  size : Std.Usize
  signers : Std.U32
  sets : alloc.vec.Vec Std.U32
  signed : alloc.vec.Vec Std.U32
  digest : Array Std.U8 64#usize

/-- [seed_engine::family::Covered]
    Source: 'seed-engine/src/family.rs' -/
structure family.Covered where
  f : Std.Usize
  bits : alloc.vec.Vec Std.U64
  picks : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  count : Std.Usize

/-- [seed_engine::keys::Long]
    Source: 'seed-engine/src/keys.rs' -/
@[discriminant isize]
inductive keys.Long where
| Aes : keys.Long
| Keccak : keys.Long

/-- [seed_engine::keys::Terms]
    Source: 'seed-engine/src/keys.rs' -/
structure keys.Terms where
  n : Std.Usize
  f : Std.Usize
  holders : Array Std.U8 64#usize
  long : keys.Long
  slots : Std.Usize

/-- [seed_engine::fq::F]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.F := Array Std.U32 11#usize

/-- [seed_engine::fq::Sum]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Sum := Array Std.U64 12#usize

/-- [seed_engine::fq::Wrapped]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Wrapped := Array Std.U64 24#usize

/-- [seed_engine::k::K]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K := Array Std.U64 4#usize

/-- [seed_engine::k::Wide]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.Wide := Array Std.U64 8#usize

/-- [seed_engine::small::Small]
    Source: 'seed-engine/src/small.rs' -/
structure small.Small where
  m : Std.Usize
  low : Std.U8

/-- [seed_engine::keys::Tag]
    Source: 'seed-engine/src/keys.rs' -/
structure keys.Tag where
  digest : alloc.vec.Vec Std.U8
  cheaters : Std.Usize
  signers : Std.U32
  signed : alloc.vec.Vec Std.U32

/-- [seed_engine::keys::Origin]
    Source: 'seed-engine/src/keys.rs' -/
@[discriminant isize]
inductive keys.Origin where
| Run : keys.Origin
| Dealt : Array Std.U8 64#usize → keys.Origin

/-- [seed_engine::Abort]
    Source: 'seed-engine/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| Order : Abort
| Used : Abort
| Test : Abort

/-- [seed_engine::keys::Report]
    Source: 'seed-engine/src/keys.rs' -/
structure keys.Report where
  kid : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize
  profile : alloc.vec.Vec Std.U8
  holders : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  keys : seed_engine.keys.Origin
  shares : seed_engine.keys.Origin

/-- [seed_engine::sealed::Hedge]
    Source: 'seed-engine/src/sealed.rs' -/
structure sealed.Hedge where
  key : Array Std.U8 32#usize
  marks : alloc.vec.Vec (Array Std.U8 64#usize)
  print : Array Std.U8 64#usize
  drawn : Std.U64

/-- [seed_engine::keys::Keys]
    Source: 'seed-engine/src/keys.rs' -/
structure keys.Keys where
  terms : keys.Terms
  me : Std.Usize
  «name» : Array Std.U8 64#usize
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  sets : alloc.vec.Vec Std.U32
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)
  crews : alloc.vec.Vec Std.U32
  covers : alloc.vec.Vec (Array Std.U8 32#usize)
  tag : keys.Tag
  origin : keys.Origin
  salt : Array Std.U8 64#usize
  «seal» : Option sealed.Hedge

/-- [seed_engine::lanes::States]
    Source: 'seed-engine/src/lanes.rs' -/
structure lanes.States where
  words : Array (Array Std.U64 4#usize) 25#usize
  between : Array (Array Std.U64 4#usize) 25#usize

/-- [seed_engine::large::Six]
    Source: 'seed-engine/src/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six := Array Std.U64 6#usize

/-- [seed_engine::link::powers::Tables]
    Source: 'seed-engine/src/link/powers.rs' -/
structure link.powers.Tables where
  width : Std.Usize
  windows : Std.Usize
  entries : alloc.vec.Vec k.K

/-- [seed_engine::link::powers::Chain]
    Source: 'seed-engine/src/link/powers.rs' -/
structure link.powers.Chain where
  steps : alloc.vec.Vec (Std.Usize × Std.Usize)
  exponents : alloc.vec.Vec Std.U32
  rows : alloc.vec.Vec (Option Std.Usize)

/-- [seed_engine::link::tree::Coins]
    Source: 'seed-engine/src/link/tree.rs' -/
structure link.tree.Coins where
  g : Array Std.U8 64#usize
  owner : Std.Usize
  parts : Std.Usize
  h : Array Std.U8 64#usize
  read : Bool

/-- Trait declaration: [seed_engine::link::tree::Sink]
    Source: 'seed-engine/src/link/tree.rs' -/
structure link.tree.Sink (Self : Type) where
  word : Self → Std.Usize → Array k.K 64#usize → Result Self

/-- Trait declaration: [seed_engine::link::tree::Leaves]
    Source: 'seed-engine/src/link/tree.rs' -/
structure link.tree.Leaves (Self : Type) (A : Type) (B : Type) where
  words : Self → A → Result Std.Usize
  pour : forall {S : Type} (SinkInst : link.tree.Sink S), Self → A → B → S →
    Result S

/-- [seed_engine::link::tree::Sums]
    Source: 'seed-engine/src/link/tree.rs' -/
structure link.tree.Sums where
  low : alloc.vec.Vec k.K
  middle : alloc.vec.Vec k.K
  high : alloc.vec.Vec k.K
  side : Option Std.Usize
  square : k.Wide
  «end» : k.Wide
  left : Array k.K 64#usize
  right : Array k.K 64#usize

/-- [seed_engine::link::tree::Layer]
    Source: 'seed-engine/src/link/tree.rs' -/
structure link.tree.Layer where
  v : alloc.vec.Vec k.K
  len : Std.Usize

/-- [seed_engine::link::tree::Build]
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Build := link.tree.Layer × link.tree.Layer

/-- [seed_engine::link::tree::Bound]
    Source: 'seed-engine/src/link/tree.rs' -/
def _root_.seed_engine.link.tree.Bound := link.tree.Layer × k.K

/-- [seed_engine::link::tree::Prover]
    Source: 'seed-engine/src/link/tree.rs' -/
structure link.tree.Prover where
  out : alloc.vec.Vec k.K
  c : k.K
  both : k.K
  u : alloc.vec.Vec k.K
  s : alloc.vec.Vec k.K

/-- [seed_engine::link::tree::Claims]
    Source: 'seed-engine/src/link/tree.rs' -/
structure link.tree.Claims where
  left : alloc.vec.Vec k.K
  right : alloc.vec.Vec k.K
  claims : alloc.vec.Vec k.K
  last : k.K
  u : alloc.vec.Vec k.K

/-- [seed_engine::program::Use]
    Source: 'seed-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Use where
| Source : program.Use
| Mask : program.Use
| Blind : program.Use
| Release : program.Use
| RunMask : program.Use
| RunBlind : program.Use

/-- [seed_engine::long::Reader]
    Source: 'seed-engine/src/long.rs' -/
structure long.Reader where
  long : keys.Long
  start : Array Std.U64 25#usize
  states : lanes.States
  pages : alloc.vec.Vec Std.U8
  numbers : alloc.vec.Vec (Array Std.U8 16#usize)
  blocks : alloc.vec.Vec (Array Std.U8 16#usize)

/-- Trait declaration: [seed_engine::long::Strings]
    Source: 'seed-engine/src/long.rs' -/
structure long.Strings (Self : Type) where
  SHORT : Result Bool
  extSinkInst : ext.Sink Self
  refused : Self → Result (Slice Std.Usize)
  replace : Self → Std.Usize → Std.U32 → Result Self

/-- [seed_engine::name::Salt]
    Source: 'seed-engine/src/name.rs' -/
structure name.Salt where
  kid : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  bytes : Array Std.U8 64#usize
  print : Option (zeroize.Zeroizing (Array Std.U8 64#usize))

/-- [seed_engine::name::Request]
    Source: 'seed-engine/src/name.rs' -/
structure name.Request where
  kid : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  preparers : Std.U32
  outsiders : Std.U32
  body : alloc.vec.Vec Std.U8
  salts : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [seed_engine::pads::Pads]
    Source: 'seed-engine/src/pads.rs' -/
structure pads.Pads where
  states : lanes.States
  given : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  read : Array Std.Usize 4#usize

/-- [seed_engine::terms::Part]
    Source: 'seed-engine/src/terms.rs' -/
@[discriminant isize]
inductive terms.Part where
| Bytes : alloc.vec.Vec Std.U8 → terms.Part
| Values : alloc.vec.Vec Std.U32 → terms.Part
| Wide : alloc.vec.Vec Std.U64 → Std.Usize → terms.Part
| Primes : alloc.vec.Vec Std.U64 → terms.Part
| Short : alloc.vec.Vec Std.U32 → terms.Part
| Large : alloc.vec.Vec Std.U64 → terms.Part

/-- [seed_engine::pieces::Pieces]
    Source: 'seed-engine/src/pieces.rs' -/
structure pieces.Pieces where
  long : keys.Long
  sets : alloc.vec.Vec Std.U32
  streams : alloc.vec.Vec (Array Std.U8 64#usize)
  reader : seed_engine.long.Reader
  numbers : alloc.vec.Vec (Array Std.U8 16#usize)
  blocks : alloc.vec.Vec (Array Std.U8 16#usize)
  runs : alloc.vec.Vec (Std.Usize × Std.Usize)

/-- [seed_engine::pieces::Words]
    Source: 'seed-engine/src/pieces.rs' -/
structure pieces.Words where
  out : alloc.vec.Vec Std.U64
  «from» : Std.Usize

/-- [seed_engine::pieces::Blocks]
    Source: 'seed-engine/src/pieces.rs' -/
structure pieces.Blocks where
  out : alloc.vec.Vec (Array Std.U8 16#usize)
  «from» : Std.Usize

/-- [seed_engine::roots::Logs]
    Source: 'seed-engine/src/roots.rs' -/
structure roots.Logs where
  powers : alloc.vec.Vec Std.U32
  slots : alloc.vec.Vec Std.U16

/-- [seed_engine::sealed::Process]
    Source: 'seed-engine/src/sealed.rs' -/
structure sealed.Process where
  build : Array Std.U8 64#usize
  made : Std.U32
  names : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)
  digests : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [seed_engine::sealed::Birth]
    Source: 'seed-engine/src/sealed.rs' -/
structure sealed.Birth where
  build : Array Std.U8 64#usize
  number : Std.U32

/-- [seed_engine::setup::sealed::Sealing]
    Source: 'seed-engine/src/setup/sealed.rs' -/
structure setup.sealed.Sealing where
  lasting : zeroize.Zeroizing (Array Std.U8 32#usize)
  birth : sealed.Birth
  names : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)
  held : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [seed_engine::setup::Setup]
    Source: 'seed-engine/src/setup.rs' -/
structure setup.Setup where
  keys : seed_engine.keys.Keys
  round : Std.Usize
  kems : alloc.vec.Vec Std.U8
  own : zeroize.Zeroizing (Array Std.U8 64#usize)
  fresh : zeroize.Zeroizing (Array Std.U8 64#usize)
  salt : Array Std.U8 64#usize
  held : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  without : Std.U64
  sealing : Option setup.sealed.Sealing

end seed_engine
