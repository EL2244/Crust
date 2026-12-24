-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeJoined.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::pool::Public]
    Source: 'glaze/joined/src/pool.rs' -/
structure pool.Public where
  sid : Array Std.U8 64#usize
  last : Array Std.U8 64#usize
  set : alloc.vec.Vec Std.Usize
  blocks : Std.Usize

/-- [glaze_joined::coordinator::Block]
    Source: 'glaze/joined/src/coordinator.rs' -/
structure coordinator.Block where
  group : keys.Group
  pool : glaze_joined.pool.Public
  block : Std.Usize
  cms : alloc.vec.Vec (Array Std.U8 64#usize)
  sums : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  tree : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))
  seeds : alloc.vec.Vec Std.U8
  mu : Array Std.U8 64#usize
  picks : alloc.vec.Vec (Option steer.Pick)
  scores : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)

/-- [glaze_joined::nonce::Rounder]
    Source: 'glaze/joined/src/nonce.rs' -/
structure nonce.Rounder where
  high : Array Std.U64 212#usize
  low : Array Std.U64 212#usize
  large : Array Std.U128 12#usize
  total : Std.U128

/-- [glaze_joined::nonce::Ratio]
    Source: 'glaze/joined/src/nonce.rs' -/
structure nonce.Ratio where
  c : Std.U128
  d : Std.U128
  whole : Std.U128
  part : Std.U128

/-- [glaze_joined::sign::Approval]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Approval where
  key : Array Std.U8 64#usize
  set : Slice Std.Usize
  message : Slice Std.U8

/-- [glaze_joined::sign::Signer]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Signer where
  group : alloc.sync.Arc keys.Group
  key : keys.Key
  pool : Option sign.Pool
  last : Option (Array Std.U8 64#usize)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::open_leaf::{closure}]
    Source: 'glaze/joined/src/sign.rs' -/
@[reducible]
def _root_.glaze_joined.sign.Pool.open_leaf.closure := Unit

/-- [glaze_joined::sign::Claim]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Claim where
  party : Std.Usize
  content : Array Std.U8 64#usize
  c_tilde : Array Std.U8 64#usize
  score : glaze_proof.field.Fp
  link : Array glaze_proof.field.Fp 4#usize
  tie : Array glaze_proof.field.Fp 4#usize

/-- [glaze_joined::sign::Call]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Call where
  k : Std.Usize
  sum : alloc.vec.Vec Std.U8
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  seeds : alloc.vec.Vec Std.U8
  scores : alloc.vec.Vec glaze_proof.field.Fp

end glaze_joined
