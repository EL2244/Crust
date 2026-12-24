-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.PingoHelped.Funs
import Rust.PingoKeys.Funs
import Rust.PingoParts.Funs
import Rust.PingoHelpedKeys.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::binary::Big]
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.Big := Array Std.U32 8#usize

/-- [glaze_helped::ahead::blocks::Approval]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Approval where
  did : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  set : alloc.vec.Vec Std.Usize
  signers : alloc.vec.Vec Std.Usize
  party : Std.Usize
  ctx : alloc.vec.Vec Std.U8
  message : alloc.vec.Vec Std.U8

/-- [glaze_helped::ahead::values::Screens]
    Source: 'glaze/helped/src/ahead/values.rs' -/
structure ahead.values.Screens where
  prime : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)
  binary : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)

/-- [glaze_helped::ahead::blocks::Own]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Own where
  prime : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)
  binary : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)
  screens : ahead.values.Screens

/-- [glaze_helped::ahead::blocks::Series]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
inductive ahead.blocks.Series where
| Open :
  (pingo.seeds.Known × (alloc.vec.Vec (Array Std.U8 64#usize))) →
  Option ahead.blocks.Own →
  ahead.blocks.Series
| Spent : ahead.blocks.Series
def _root_.glaze_helped.ahead.blocks.Series.read_discriminant (x : ahead.blocks.Series) : Std.Isize :=
  match x with
  | ahead.blocks.Series.Open .. => 0#isize
  | ahead.blocks.Series.Spent .. => 1#isize
instance ahead.blocks.Series.discriminant : Discriminant (ahead.blocks.Series) Std.Isize := ⟨ahead.blocks.Series.read_discriminant⟩

/-- [glaze_helped::ahead::blocks::Drawn]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Drawn where
  fixed : alloc.vec.Vec pingo.latent.Fixed
  salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  void : alloc.vec.Vec Bool
  latents : alloc.vec.Vec glaze.latent.Latent
  nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))
  sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize))
  sd : zeroize.Zeroizing (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize

/-- [glaze_helped::ahead::blocks::Bound]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Bound where
  ct : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [glaze_helped::ahead::blocks::Scored]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Scored where
  ct : Array Std.U8 64#usize
  picks : alloc.vec.Vec (Option glaze.steer.Pick)
  scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64)
  sent : alloc.vec.Vec Std.U16

/-- [glaze_helped::ahead::blocks::Proved]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Proved where
  ct : Array Std.U8 64#usize
  k : Std.Usize
  hash : Array Std.U8 48#usize
  sent : Std.U16
  proof : alloc.vec.Vec Std.U8
  twist : (Std.U64 × (alloc.vec.Vec Std.I32))
  nonce : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))
  own : Option ahead.blocks.Own
  rest : Option (pingo.relation.Claim × (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))

/-- [glaze_helped::ahead::Call]
    Source: 'glaze/helped/src/ahead.rs' -/
structure ahead.Call where
  b : Std.Usize
  k : Std.Usize
  ct : Array Std.U8 64#usize
  hash : Array Std.U8 48#usize
  c : Array Std.I64 256#usize
  scores : alloc.vec.Vec Std.U16

/-- [glaze_helped::ahead::Proof]
    Source: 'glaze/helped/src/ahead.rs' -/
structure ahead.Proof where
  salt : Array Std.U8 32#usize
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  masked : alloc.vec.Vec Std.I128
  chi : Std.U16
  folding : alloc.vec.Vec pingo.field.Fe

/-- [glaze_helped::ahead::blocks::Seen]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Seen where
  call : ahead.Call
  proofs : alloc.vec.Vec ahead.Proof
  first : Array Std.U8 64#usize
  coin : pingo.field.Fe
  second : alloc.vec.Vec Std.U8

/-- [glaze_helped::ahead::blocks::Opened]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
structure ahead.blocks.Opened where
  vw : Array Std.U8 64#usize
  hash : Array Std.U8 48#usize
  nonce : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))
  own : ahead.blocks.Own

/-- [glaze_helped::ahead::blocks::Block]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
inductive ahead.blocks.Block where
| Rooted : zeroize.Zeroizing (Array Std.U8 32#usize) → ahead.blocks.Block
| Committed : ahead.blocks.Drawn → ahead.blocks.Block
| Bound : ahead.blocks.Drawn → ahead.blocks.Bound → ahead.blocks.Block
| Scored : ahead.blocks.Drawn → ahead.blocks.Scored → ahead.blocks.Block
| Proved : ahead.blocks.Proved → ahead.blocks.Block
| Coined : ahead.blocks.Proved → ahead.blocks.Seen → ahead.blocks.Block
| Folded : ahead.blocks.Proved → ahead.blocks.Seen → ahead.blocks.Block
| Opened : ahead.blocks.Opened → ahead.blocks.Block
| Used : ahead.blocks.Block
def _root_.glaze_helped.ahead.blocks.Block.read_discriminant (x : ahead.blocks.Block) : Std.Isize :=
  match x with
  | ahead.blocks.Block.Rooted .. => 0#isize
  | ahead.blocks.Block.Committed .. => 1#isize
  | ahead.blocks.Block.Bound .. => 2#isize
  | ahead.blocks.Block.Scored .. => 3#isize
  | ahead.blocks.Block.Proved .. => 4#isize
  | ahead.blocks.Block.Coined .. => 5#isize
  | ahead.blocks.Block.Folded .. => 6#isize
  | ahead.blocks.Block.Opened .. => 7#isize
  | ahead.blocks.Block.Used .. => 8#isize
instance ahead.blocks.Block.discriminant : Discriminant (ahead.blocks.Block) Std.Isize := ⟨ahead.blocks.Block.read_discriminant⟩

/-- [glaze_helped::ahead::Sizes]
    Source: 'glaze/helped/src/ahead.rs' -/
structure ahead.Sizes where
  coin : Bool
  series : Std.Usize
  blocks : Std.Usize
  attempts : Std.Usize
  holders : Std.Usize
  signers : Std.Usize

/-- [glaze_helped::ahead::fold::Basis]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.fold.Basis := alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)

/-- [glaze_helped::ahead::values::Held]
    Source: 'glaze/helped/src/ahead/values.rs' -/
structure ahead.values.Held where
  pid : Array Std.U8 64#usize
  sizes : ahead.Sizes
  phi : alloc.vec.Vec (Array Std.U64 8#usize)
  small : alloc.vec.Vec Std.U8
  basis : ahead.fold.Basis
  lambda : pingo.field.Fe
  twin : ahead.binary.Big
  powers : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)

/-- [glaze_helped::ahead::pool::Passed]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
structure ahead.pool.Passed where
  pid : Array Std.U8 64#usize
  coins : pingo.engine.Coins
  held : ahead.values.Held
  series : alloc.vec.Vec ahead.blocks.Series
  blocks : alloc.vec.Vec ahead.blocks.Block

/-- [glaze_helped::ahead::pool::Ready]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
structure ahead.pool.Ready where
  pool : ahead.pool.Passed
  tr : Array Std.U8 64#usize
  roots : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))
  one : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)
  twin : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)
  kappa : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)

/-- [glaze_helped::ahead::values::Bits]
    Source: 'glaze/helped/src/ahead/values.rs' -/
structure ahead.values.Bits where
  own : Array Std.U16 13#usize
  points : alloc.vec.Vec pingo.field.Fe

/-- [glaze_helped::ahead::Roots]
    Source: 'glaze/helped/src/ahead.rs' -/
structure ahead.Roots where
  kappa : alloc.vec.Vec Std.I128
  roots : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [glaze_helped::ahead::powers::Powers]
    Source: 'glaze/helped/src/ahead/powers.rs' -/
structure ahead.powers.Powers where
  pid : Array Std.U8 64#usize
  series : Std.Usize
  round : Std.Usize
  g : Array Std.U8 64#usize
  z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)
  mu : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)
  kept : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)

/-- [glaze_helped::ahead::pool::Power]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
inductive ahead.pool.Power where
| Running : ahead.powers.Powers → ahead.pool.Power
| Passed : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe) → ahead.pool.Power
def _root_.glaze_helped.ahead.pool.Power.read_discriminant (x : ahead.pool.Power) : Std.Isize :=
  match x with
  | ahead.pool.Power.Running .. => 0#isize
  | ahead.pool.Power.Passed .. => 1#isize
instance ahead.pool.Power.discriminant : Discriminant (ahead.pool.Power) Std.Isize := ⟨ahead.pool.Power.read_discriminant⟩

/-- [glaze_helped::ahead::pool::Coin]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
inductive ahead.pool.Coin where
| Running : pingo.engine.Engine → ahead.pool.Coin
| Passed : pingo.engine.Coins → ahead.pool.Coin
def _root_.glaze_helped.ahead.pool.Coin.read_discriminant (x : ahead.pool.Coin) : Std.Isize :=
  match x with
  | ahead.pool.Coin.Running .. => 0#isize
  | ahead.pool.Coin.Passed .. => 1#isize
instance ahead.pool.Coin.discriminant : Discriminant (ahead.pool.Coin) Std.Isize := ⟨ahead.pool.Coin.read_discriminant⟩

/-- [glaze_helped::ahead::pool::Engines]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
structure ahead.pool.Engines where
  pid : Array Std.U8 64#usize
  round : Std.Usize
  coins : ahead.pool.Coin
  powers : ahead.pool.Power

/-- [glaze_helped::ahead::pool::Stage]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
inductive ahead.pool.Stage where
| Named : alloc.vec.Vec Std.U8 → Array Std.U8 32#usize → ahead.pool.Stage
| Engines : ahead.pool.Engines → ahead.pool.Stage
| Rooted : ahead.pool.Passed → alloc.vec.Vec Std.U8 → ahead.pool.Stage
| Tossed :
  ahead.pool.Passed →
  ((Array Std.U8 64#usize) × pingo.field.Fe) →
  alloc.vec.Vec ahead.Roots →
  ahead.pool.Stage
| Echoed : ahead.pool.Ready → ahead.pool.Stage
| Ready : ahead.pool.Ready → ahead.pool.Stage
| Ended : ahead.pool.Stage
def _root_.glaze_helped.ahead.pool.Stage.read_discriminant (x : ahead.pool.Stage) : Std.Isize :=
  match x with
  | ahead.pool.Stage.Named .. => 0#isize
  | ahead.pool.Stage.Engines .. => 1#isize
  | ahead.pool.Stage.Rooted .. => 2#isize
  | ahead.pool.Stage.Tossed .. => 3#isize
  | ahead.pool.Stage.Echoed .. => 4#isize
  | ahead.pool.Stage.Ready .. => 5#isize
  | ahead.pool.Stage.Ended .. => 6#isize
instance ahead.pool.Stage.discriminant : Discriminant (ahead.pool.Stage) Std.Isize := ⟨ahead.pool.Stage.read_discriminant⟩

/-- [glaze_helped::ahead::pool::Pool]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
structure ahead.pool.Pool where
  key : alloc.sync.Arc glaze_helped.key.Key
  z : ahead.Sizes
  stage : ahead.pool.Stage

/-- [glaze_helped::ahead::View]
    Source: 'glaze/helped/src/ahead.rs' -/
structure ahead.View where
  pid : Array Std.U8 64#usize
  call : ahead.Call
  series : Std.Usize
  parties : Slice Std.Usize
  proofs : Slice ahead.Proof
  twists : Slice (Std.U64 × (alloc.vec.Vec Std.I32))
  weights : Slice pingo.field.Fe
  first : Array Std.U8 64#usize
  coin : pingo.field.Fe
  second : Slice (alloc.vec.Vec pingo.field.Fe)

/-- [glaze_helped::ahead::fold::Shown]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
structure ahead.fold.Shown where
  st : pingo.relation.Statement
  masked : Slice Std.I128
  chi : Std.U16
  folding : Slice pingo.field.Fe

/-- [glaze_helped::ahead::coordinator::Coordinator]
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
structure ahead.coordinator.Coordinator where
  group : alloc.sync.Arc key.Group
  order : alloc.vec.Vec Std.Usize
  request : alloc.vec.Vec Std.U8
  z : ahead.Sizes
  basis : ahead.fold.Basis
  pid : Array Std.U8 64#usize
  round : Std.Usize
  relay : Option pingo.engine.Relay
  coins : pingo.engine.Coins
  roots : alloc.vec.Vec ahead.Roots
  lst : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize
  one : pingo.field.Fe
  kappa : alloc.vec.Vec pingo.field.Fe
  prime : alloc.vec.Vec pingo.field.Fe
  binary : alloc.vec.Vec ahead.binary.Big

/-- [glaze_helped::ahead::coordinator::Committed]
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
structure ahead.coordinator.Committed where
  pid : Array Std.U8 64#usize
  b : Std.Usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [glaze_helped::ahead::coordinator::Session]
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
structure ahead.coordinator.Session where
  block : ahead.coordinator.Committed
  mu : Array Std.U8 64#usize
  ct : Array Std.U8 64#usize
  sds : alloc.vec.Vec (Array Std.U8 48#usize)
  call : Option (glaze.steer.Pick × ahead.Call × (alloc.vec.Vec Std.U8))
  proofs : alloc.vec.Vec ahead.Proof
  first : Array Std.U8 64#usize
  coin : pingo.field.Fe
  second : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)
  view : Array Std.U8 64#usize
  weights : alloc.vec.Vec pingo.field.Fe

/-- [glaze_helped::ahead::coordinator::After]
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
inductive ahead.coordinator.After where
| Engines : alloc.vec.Vec (alloc.vec.Vec Std.U8) → ahead.coordinator.After
| Roots : alloc.vec.Vec (alloc.vec.Vec Std.U8) → ahead.coordinator.After
def _root_.glaze_helped.ahead.coordinator.After.read_discriminant (x : ahead.coordinator.After) : Std.Isize :=
  match x with
  | ahead.coordinator.After.Engines .. => 0#isize
  | ahead.coordinator.After.Roots .. => 1#isize
instance ahead.coordinator.After.discriminant : Discriminant (ahead.coordinator.After) Std.Isize := ⟨ahead.coordinator.After.read_discriminant⟩

/-- [glaze_helped::ahead::coordinator::Sums]
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
structure ahead.coordinator.Sums where
  pool : alloc.vec.Vec pingo.field.Fe
  prime : alloc.vec.Vec pingo.field.Fe
  binary : alloc.vec.Vec ahead.binary.Big

/-- [glaze_helped::ahead::Shape]
    Source: 'glaze/helped/src/ahead.rs' -/
structure ahead.Shape where
  coin : Bool
  series : Std.Usize
  blocks : Std.Usize
  attempts : Std.Usize

/-- [glaze_helped::ahead::powers::Next]
    Source: 'glaze/helped/src/ahead/powers.rs' -/
inductive ahead.powers.Next where
| Send : ahead.powers.Powers → alloc.vec.Vec Std.U8 → ahead.powers.Next
| Pass : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe) → ahead.powers.Next
def _root_.glaze_helped.ahead.powers.Next.read_discriminant (x : ahead.powers.Next) : Std.Isize :=
  match x with
  | ahead.powers.Next.Send .. => 0#isize
  | ahead.powers.Next.Pass .. => 1#isize
instance ahead.powers.Next.discriminant : Discriminant (ahead.powers.Next) Std.Isize := ⟨ahead.powers.Next.read_discriminant⟩

end glaze_helped
