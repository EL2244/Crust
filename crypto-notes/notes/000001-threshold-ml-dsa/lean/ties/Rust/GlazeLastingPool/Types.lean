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
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::pool::Request]
    Source: 'glaze/lasting/src/pool.rs' -/
structure pool.Request where
  set : alloc.vec.Vec Std.Usize
  layout : glaze_lasting.layout.Layout
  plan : session.Plan
  tossed : Bool
  far : Std.U64
  key : Array Std.U8 64#usize
  «name» : Array Std.U8 65#usize
  store : Array Std.U8 64#usize
  form : params.Form

/-- [glaze_lasting::coordinator::Pool]
    Source: 'glaze/lasting/src/coordinator.rs' -/
structure coordinator.Pool where
  request : pool.Request
  channel : moulin_mpc.channel.Channel
  gather : Option moulin_mpc.gather.Gather
  round : Std.Usize
  last : alloc.vec.Vec glaze_proof.field.Fp

/-- [glaze_lasting::coordinator::Block]
    Source: 'glaze/lasting/src/coordinator.rs' -/
structure coordinator.Block where
  inner : glaze_joined.coordinator.Block
  group : glaze_joined.keys.Group
  head : alloc.vec.Vec Std.U8
  block : Std.Usize
  size : Std.Usize
  picks : alloc.vec.Vec (Option Std.U64)
  sums : alloc.vec.Vec glaze_proof.field.Fp
  proofs : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [glaze_lasting::pool::Listed]
    Source: 'glaze/lasting/src/pool.rs' -/
structure pool.Listed where
  e : alloc.vec.Vec glaze_proof.field.Fp
  mu : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)
  caps : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  leaves : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  list : alloc.vec.Vec Std.U8
  roots : alloc.vec.Vec Std.U8
  early : Array Std.U8 64#usize
  halves : alloc.vec.Vec Std.U8
  secrets : Array (Array Std.U8 32#usize) 2#usize

/-- [glaze_lasting::pool::Next]
    Source: 'glaze/lasting/src/pool.rs' -/
@[discriminant isize]
inductive pool.Next where
| Send : alloc.vec.Vec Std.U8 → pool.Next
| Write : store.Write → pool.Next
| Ready : pool.Next

/-- [glaze_lasting::pool::Run]
    Source: 'glaze/lasting/src/pool.rs' -/
structure pool.Run where
  request : pool.Request
  load : ext.Load
  place : Std.Usize
  channel : moulin_mpc.channel.Channel
  coins : moulin_mpc.coins.Coins
  tosses : moulin_mpc.toss.Tosses
  later : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 2#usize)
  pairs : Option glaze_lasting.pairs.Pairs
  session : Option glaze_lasting.session.Session
  program : Option glaze_lasting.program.Program
  pieces : alloc.vec.Vec Std.U8
  round : Std.Usize
  listed : pool.Listed
  toss : Option (Array Std.U8 64#usize)
  record : Option glaze_lasting.program.Record

end glaze_lasting
