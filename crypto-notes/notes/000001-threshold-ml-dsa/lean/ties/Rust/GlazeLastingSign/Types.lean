-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLasting.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
import Rust.GlazeLastingStreams.Funs
import Rust.GlazeLastingRing.Funs
import Rust.GlazeLastingTrees.Funs
import Rust.GlazeLastingStore.Funs
import Rust.GlazeLastingMatrix.Funs
import Rust.GlazeLastingCoin.Funs
import Rust.GlazeLastingRelation.Funs
import Rust.GlazeLastingSession.Funs
import Rust.GlazeLastingPool.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::sign::Asked]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Asked where
  k : Std.Usize
  group : Std.Usize
  sum : alloc.vec.Vec Std.U8
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  seeds : alloc.vec.Vec Std.U8
  scores : alloc.vec.Vec glaze_proof.field.Fp

/-- [glaze_lasting::sign::Scored]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Scored where
  c_tilde : alloc.vec.Vec (Array Std.U8 64#usize)
  live : alloc.vec.Vec Bool
  scores : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)

/-- [glaze_lasting::sign::Bound]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Bound where
  digest : Array Std.U8 64#usize
  content : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize

/-- [glaze_lasting::sign::Drawn]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Drawn where
  y : alloc.vec.Vec (Array Std.I64 256#usize)
  latent : glaze.latent.Latent
  radius : Std.I64
  fixed : glaze.latent.Fixed

/-- [glaze_lasting::sign::Committed]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Committed where
  drawn : alloc.vec.Vec sign.Drawn
  seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [glaze_lasting::sign::steps::Taken]
    Source: 'glaze/lasting/src/sign/steps.rs' -/
structure sign.steps.Taken where
  committed : sign.Committed
  bound : sign.Bound
  scored : sign.Scored
  asked : sign.Asked
  seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [glaze_lasting::sign::View]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.View where
  digest : Array Std.U8 64#usize
  links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)

/-- [glaze_lasting::sign::Called]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Called where
  y : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))
  content : Array Std.U8 64#usize
  attempt : Std.Usize
  group : Std.Usize
  c_tilde : Array Std.U8 64#usize
  scores : alloc.vec.Vec glaze_proof.field.Fp
  link : Array glaze_proof.field.Fp 4#usize
  first : Array Std.U8 64#usize
  lanes : claims.Lanes

/-- [glaze_lasting::sign::tossed::Opened]
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
structure sign.tossed.Opened where
  strings : alloc.vec.Vec Std.U8
  sent : alloc.vec.Vec Std.U8
  positions : alloc.vec.Vec (Array Std.Usize 11#usize)

/-- [glaze_lasting::sign::Weighed]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Weighed where
  called : sign.Called
  view : sign.View
  tossed : Option sign.tossed.Opened

/-- [glaze_lasting::sign::Waiting]
    Source: 'glaze/lasting/src/sign.rs' -/
@[discriminant isize]
inductive sign.Waiting where
| Multiply : sign.Waiting
| Answer :
  Std.Usize →
  sign.Weighed →
  check.Tested →
  alloc.vec.Vec Std.U8 →
  sign.Waiting

/-- [glaze_lasting::sign::tossed::Seen]
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
structure sign.tossed.Seen where
  view : sign.View
  strings : alloc.vec.Vec Std.U8
  sums : alloc.vec.Vec moulin_core.field.Fp

/-- [glaze_lasting::sign::tossed::Held]
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
structure sign.tossed.Held where
  called : sign.Called
  part : relation.tossed.Fixed
  secret : zeroize.Zeroizing (Array Std.U8 32#usize)
  path : alloc.vec.Vec Std.U8

/-- [glaze_lasting::sign::Block]
    Source: 'glaze/lasting/src/sign.rs' -/
@[discriminant isize]
inductive sign.Block where
| Fresh : sign.Block
| Committed : sign.Committed → sign.Block
| Bound : sign.Committed → sign.Bound → sign.Block
| Scored : sign.Committed → sign.Bound → sign.Scored → sign.Block
| Proved : sign.Called → sign.Block
| Fixed : sign.tossed.Held → sign.Block
| Tossed : sign.tossed.Held → sign.tossed.Seen → sign.Block
| Weighed : sign.Weighed → check.Call → sign.Block
| Spent : sign.Block

/-- [glaze_lasting::sign::Pool]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Pool where
  run : pool.Run
  state : alloc.vec.Vec sign.Block
  called : alloc.vec.Vec Bool
  waiting : Option sign.Waiting

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called::{closure}]
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[reducible]
def _root_.glaze_lasting.sign.steps.Pool.called.closure := Array Std.U8 64#usize

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::open_leaf::{closure}]
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[reducible]
def _root_.glaze_lasting.sign.steps.Pool.open_leaf.closure := Unit

/-- [glaze_lasting::sign::Signer]
    Source: 'glaze/lasting/src/sign.rs' -/
structure sign.Signer where
  group : alloc.sync.Arc glaze_joined.keys.Group
  key : glaze_joined.keys.Key
  pool : Option sign.Pool
  last : Option (Array Std.U8 64#usize)

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::first_part::{closure}]
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
@[reducible]
def _root_.glaze_lasting.sign.tossed.Pool.first_part.closure := Unit

/-- [glaze_lasting::sign::Step]
    Source: 'glaze/lasting/src/sign.rs' -/
@[discriminant isize]
inductive sign.Step where
| Send : alloc.vec.Vec Std.U8 → sign.Step
| Write : store.Write → sign.Step
| Ready : sign.Step

end glaze_lasting
