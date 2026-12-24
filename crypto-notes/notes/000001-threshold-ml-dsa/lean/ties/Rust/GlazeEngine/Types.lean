-- Written by code/translate.sh from the crate glaze-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Glaze.Funs
import Rust.MoulinUnaided.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_engine

/-- [glaze_engine::place::Placement]
    Source: 'glaze/engine/src/place.rs' -/
structure place.Placement where
  attempts : Std.Usize
  chain : Std.Usize
  «stacks» : moulin_mpc.mac.Stacks
  first : Array Std.Usize 4#usize
  groups : Array Std.Usize 4#usize
  layout : moulin_mpc.layout.Layout

/-- [glaze_engine::gates::Gates]
    Source: 'glaze/engine/src/gates.rs' -/
structure gates.Gates where
  place : glaze_engine.place.Placement
  far : Std.U64
  stage : Std.Usize
  coefficients : Array moulin_core.field.Fp 128#usize
  inverses : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)
  stored : alloc.vec.Vec moulin_mpc.program.Stored
  next_bit : Option Std.Usize
  chain : moulin_mpc.program.Wires
  pairs : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored)
  triple : moulin_mpc.program.Wires
  level : alloc.vec.Vec moulin_mpc.program.Wires
  links : Array moulin_mpc.program.Opened 3#usize
  tie : moulin_mpc.program.Opened
  e : moulin_mpc.program.Wires

/-- [glaze_engine::place::Sign]
    Source: 'glaze/engine/src/place.rs' -/
@[discriminant isize]
inductive place.Sign where
| Chain : Std.Usize → place.Sign
| Index : Std.Usize → place.Sign

/-- [glaze_engine::place::Kind]
    Source: 'glaze/engine/src/place.rs' -/
@[discriminant isize]
inductive place.Kind where
| One : place.Kind
| Pair : place.Kind
| Base : place.Kind
| Five : place.Kind

/-- [glaze_engine::pool::Request]
    Source: 'glaze/engine/src/pool.rs' -/
structure pool.Request where
  set : alloc.vec.Vec Std.Usize
  attempts : Std.Usize
  chain : Std.Usize
  far : Std.U64
  group : Array Std.U8 64#usize
  signers : Std.Usize
  parties : Std.Usize
  row : Std.U8
  «name» : Option (Array Std.U8 65#usize)

/-- [glaze_engine::pool::Phase]
    Source: 'glaze/engine/src/pool.rs' -/
@[discriminant isize]
inductive pool.Phase where
| Engine : Std.Usize → pool.Phase
| Program : pool.Phase
| Check : Std.Usize → pool.Phase

/-- [glaze_engine::pool::Own]
    Source: 'glaze/engine/src/pool.rs' -/
structure pool.Own where
  pairs : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  request : pool.Request

/-- [glaze_engine::pool::Pool]
    Source: 'glaze/engine/src/pool.rs' -/
structure pool.Pool (E : Type) where
  channel : moulin_mpc.channel.Channel
  coins : moulin_mpc.coins.Coins
  prep : moulin_mpc.prep.Prep E
  gates : glaze_engine.gates.Gates
  phase : pool.Phase
  own : Option pool.Own
  kept : alloc.vec.Vec glaze.session.Coin

end glaze_engine
