-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.PingoHelped.Funs
import Rust.PingoKeys.Funs
import Rust.PingoParts.Funs
import Rust.PingoHelpedKeys.Funs
import Rust.PingoHelpedDealt.Funs
import Rust.PingoHelpedDealtCalls.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Dealing]

/-- [glaze_helped::dealt::coordinator::Coordinator]
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
structure dealt.coordinator.Coordinator where
  group : alloc.sync.Arc key.Group
  steering : glaze.steer.Table
  layout : pingo.engine.Layout
  pid : Array Std.U8 64#usize
  relay : Option dealt.engine.Relay
  coins : pingo.engine.Coins
  lst : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize
  linked : Array Std.U8 64#usize

/-- [glaze_helped::dealt::coordinator::Committed]
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
structure dealt.coordinator.Committed where
  pid : Array Std.U8 64#usize
  b : Std.Usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [glaze_helped::dealt::coordinator::Session]
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
structure dealt.coordinator.Session where
  block : dealt.coordinator.Committed
  mu : Array Std.U8 64#usize
  ct : Array Std.U8 64#usize
  sds : alloc.vec.Vec (Array Std.U8 48#usize)
  call : Option (glaze.steer.Pick × (alloc.vec.Vec Std.U8))
  view : Array Std.U8 64#usize

/-- [glaze_helped::dealt::coordinator::After]
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
inductive dealt.coordinator.After where
| Coins : alloc.vec.Vec (alloc.vec.Vec Std.U8) → dealt.coordinator.After
| Roots : alloc.vec.Vec (alloc.vec.Vec Std.U8) → dealt.coordinator.After
def _root_.glaze_helped.dealt.coordinator.After.read_discriminant (x : dealt.coordinator.After) : Std.Isize :=
  match x with
  | dealt.coordinator.After.Coins .. => 0#isize
  | dealt.coordinator.After.Roots .. => 1#isize
instance dealt.coordinator.After.discriminant : Discriminant (dealt.coordinator.After) Std.Isize := ⟨dealt.coordinator.After.read_discriminant⟩

/-- [glaze_helped::dealt::session::block::Early]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
structure dealt.session.block.Early where
  seed : zeroize.Zeroizing (Array Std.U8 32#usize)
  made : dealt.deal.Made
  nodes : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [glaze_helped::dealt::session::block::Drawn]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
structure dealt.session.block.Drawn where
  fixed : alloc.vec.Vec dealt.attempt.Fixed
  salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  void : alloc.vec.Vec Bool
  latents : alloc.vec.Vec glaze.latent.Latent
  nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))
  sd : zeroize.Zeroizing (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize

/-- [glaze_helped::dealt::session::block::Bound]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
structure dealt.session.block.Bound where
  ct : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [glaze_helped::dealt::session::block::Scored]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
structure dealt.session.block.Scored where
  picks : alloc.vec.Vec (Option glaze.steer.Pick)
  scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64)
  sent : alloc.vec.Vec Std.U16

/-- [glaze_helped::dealt::session::block::Proved]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
structure dealt.session.block.Proved where
  ct : Array Std.U8 64#usize
  k : Std.Usize
  pick : glaze.steer.Pick
  sent : Std.U16
  proof : alloc.vec.Vec Std.U8
  shifts : Array Std.U32 2#usize
  matrix : alloc.vec.Vec Std.I32
  made : dealt.deal.Made
  nonce : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))

/-- [glaze_helped::dealt::session::block::Block]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
inductive dealt.session.block.Block where
| Rooted : dealt.session.block.Early → dealt.session.block.Block
| Committed :
  dealt.session.block.Early →
  dealt.session.block.Drawn →
  dealt.session.block.Block
| Bound :
  dealt.session.block.Early →
  dealt.session.block.Drawn →
  dealt.session.block.Bound →
  dealt.session.block.Block
| Scored :
  dealt.session.block.Early →
  dealt.session.block.Drawn →
  Array Std.U8 64#usize →
  dealt.session.block.Scored →
  dealt.session.block.Block
| Proved : dealt.session.block.Proved → dealt.session.block.Block
| Used : dealt.session.block.Block
def _root_.glaze_helped.dealt.session.block.Block.read_discriminant (x : dealt.session.block.Block) : Std.Isize :=
  match x with
  | dealt.session.block.Block.Rooted .. => 0#isize
  | dealt.session.block.Block.Committed .. => 1#isize
  | dealt.session.block.Block.Bound .. => 2#isize
  | dealt.session.block.Block.Scored .. => 3#isize
  | dealt.session.block.Block.Proved .. => 4#isize
  | dealt.session.block.Block.Used .. => 5#isize
instance dealt.session.block.Block.discriminant : Discriminant (dealt.session.block.Block) Std.Isize := ⟨dealt.session.block.Block.read_discriminant⟩

/-- [glaze_helped::dealt::session::Rooted]
    Source: 'glaze/helped/src/dealt/session.rs' -/
structure dealt.session.Rooted where
  pid : Array Std.U8 64#usize
  passed : dealt.engine.Passed
  blocks : alloc.vec.Vec dealt.session.block.Block
  common : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  pooled : alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp)
  ahead : alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts)

/-- [glaze_helped::key::dealt::Key]
    Source: 'glaze/helped/src/key/dealt.rs' -/
structure key.dealt.Key where
  group : alloc.sync.Arc key.Group
  steering : glaze.steer.Table
  groups : dealt.groups.Groups
  turn : key.Turn

/-- [glaze_helped::dealt::session::Ready]
    Source: 'glaze/helped/src/dealt/session.rs' -/
structure dealt.session.Ready where
  tr : Array Std.U8 64#usize
  linked : Array Std.U8 64#usize
  values : zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big)

/-- [glaze_helped::dealt::session::Linked]
    Source: 'glaze/helped/src/dealt/session.rs' -/
structure dealt.session.Linked where
  tr : Array Std.U8 64#usize
  message : alloc.vec.Vec Std.U8
  points : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)

/-- [glaze_helped::dealt::session::Stage]
    Source: 'glaze/helped/src/dealt/session.rs' -/
inductive dealt.session.Stage where
| Named : alloc.vec.Vec Std.U8 → Array Std.U8 32#usize → dealt.session.Stage
| Coins : Array Std.U8 64#usize → dealt.engine.Engine → dealt.session.Stage
| Rooted :
  dealt.session.Rooted →
  zeroize.Zeroizing (Array Std.U8 32#usize) →
  dealt.session.Stage
| Tossed : dealt.session.Rooted → Array Std.U8 64#usize → dealt.session.Stage
| Linked : dealt.session.Rooted → dealt.session.Linked → dealt.session.Stage
| Ready : dealt.session.Rooted → dealt.session.Ready → dealt.session.Stage
| Ended : dealt.session.Stage
def _root_.glaze_helped.dealt.session.Stage.read_discriminant (x : dealt.session.Stage) : Std.Isize :=
  match x with
  | dealt.session.Stage.Named .. => 0#isize
  | dealt.session.Stage.Coins .. => 1#isize
  | dealt.session.Stage.Rooted .. => 2#isize
  | dealt.session.Stage.Tossed .. => 3#isize
  | dealt.session.Stage.Linked .. => 4#isize
  | dealt.session.Stage.Ready .. => 5#isize
  | dealt.session.Stage.Ended .. => 6#isize
instance dealt.session.Stage.discriminant : Discriminant (dealt.session.Stage) Std.Isize := ⟨dealt.session.Stage.read_discriminant⟩

/-- [glaze_helped::dealt::session::Pool]
    Source: 'glaze/helped/src/dealt/session.rs' -/
structure dealt.session.Pool where
  key : alloc.sync.Arc glaze_helped.key.dealt.Key
  layout : pingo.engine.Layout
  stage : dealt.session.Stage

/-- [glaze_helped::dealt::session::block::Call]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
structure dealt.session.block.Call where
  b : Std.Usize
  scores : alloc.vec.Vec Std.U16
  proofs : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  ahead : alloc.vec.Vec dealt.deal.Drafts
  delta : zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big)
  blinds : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))

/-- [glaze_helped::dealt::session::block::Proof]
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
structure dealt.session.block.Proof where
  salt : Array Std.U8 32#usize
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  root : Array Std.U8 64#usize
  chi : Std.U16
  body : dealt.relation.Body

end glaze_helped
