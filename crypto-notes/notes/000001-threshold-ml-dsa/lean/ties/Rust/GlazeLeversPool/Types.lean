-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLevers.Funs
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
import Rust.GlazeLastingSign.Funs
import Rust.GlazeLastingTransfers.Funs
import Rust.GlazeLastingSetup.Funs
import Rust.GlazeSamplesTags.Funs
import Rust.GlazeSamplesInner.Funs
import Rust.GlazeSamplesStore.Funs
import Rust.GlazeSamplesSetup.Funs
import Rust.GlazeSamplesScore.Funs
import Rust.GlazeSamplesRelation.Funs
import Rust.GlazeSamplesMember.Funs
import Rust.GlazeSamplesRounds.Funs
import Rust.GlazeLeversLayout.Funs
import Rust.GlazeLeversCoin.Funs
import Rust.GlazeLeversSession.Funs
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::pool::Request]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
structure pool.Request where
  set : alloc.vec.Vec Std.Usize
  layout : glaze_lasting_levers.layout.Layout
  plan : session.Plan
  numbers : glaze_lasting_samples.relation.Numbers
  far : Std.U64
  ahead : Bool
  key : Array Std.U8 64#usize
  «name» : Array Std.U8 65#usize
  store : Array Std.U8 64#usize
  form : glaze_lasting_samples.params.Form

/-- [glaze_lasting_levers::coordinator::Pool]
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
structure coordinator.Pool where
  request : pool.Request
  channel : moulin_mpc.channel.Channel
  round : Std.Usize
  chain : glaze_lasting_levers.chain.Chain
  gather : Option moulin_mpc.gather.Gather
  sums : Option session.Sums
  carries : Option session.Carries
  values : alloc.vec.Vec moulin_core.field.Fp
  frames : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  closed : Option ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  last : alloc.vec.Vec (Option glaze_proof.field.Fp)

/-- [glaze_lasting_levers::pool::Stage]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[discriminant isize]
inductive pool.Stage where
| Nonces : pool.Stage
| Upload : pool.Stage
| Toss : pool.Stage
| Project : pool.Stage
| Early : pool.Stage
| Chain : pool.Stage

/-- [glaze_lasting_levers::coordinator::Parts]
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
structure coordinator.Parts where
  listed : alloc.vec.Vec Std.U8
  handed : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [glaze_lasting_levers::coordinator::Block]
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
structure coordinator.Block where
  inner : glaze_joined.coordinator.Block
  group : glaze_joined.keys.Group
  head : alloc.vec.Vec Std.U8
  block : Std.Usize
  size : Std.Usize
  picks : alloc.vec.Vec (Option Std.U64)
  sums : alloc.vec.Vec glaze_proof.field.Fp
  proofs : alloc.vec.Vec coordinator.Parts

/-- [glaze_lasting_levers::pool::Levers]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
structure pool.Levers where
  «class» : class.Class
  tree : Bool
  ahead : Bool

/-- [glaze_lasting_levers::pool::Listed]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
structure pool.Listed where
  e : alloc.vec.Vec glaze_proof.field.Fp
  mu : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)
  leaves : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  list : alloc.vec.Vec Std.U8
  secret : Array Std.U8 32#usize

/-- [glaze_lasting_levers::pool::Next]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[discriminant isize]
inductive pool.Next where
| Send : alloc.vec.Vec Std.U8 → pool.Next
| Write : glaze_lasting_samples.store.Write → pool.Next
| Ready : pool.Next

/-- [glaze_lasting_levers::pool::Run]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
structure pool.Run where
  request : pool.Request
  load : glaze_lasting.ext.Load
  place : Std.Usize
  channel : moulin_mpc.channel.Channel
  coins : moulin_mpc.coins.Coins
  tosses : moulin_mpc.toss.Tosses
  later : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 2#usize)
  pairs : Option glaze_lasting.pairs.Pairs
  session : Option glaze_lasting_levers.session.Session
  chain : glaze_lasting_levers.chain.Chain
  programs : alloc.vec.Vec (Option program.Program)
  tossed : Array Std.U8 64#usize
  pieces : alloc.vec.Vec Std.U8
  round : Std.Usize
  listed : pool.Listed
  toss : Option (Array Std.U8 64#usize)
  ready : alloc.vec.Vec (Option (program.Record × (Array Std.U8 64#usize)))
  spare : alloc.vec.Vec moulin_core.field.Fp

end glaze_lasting_levers
