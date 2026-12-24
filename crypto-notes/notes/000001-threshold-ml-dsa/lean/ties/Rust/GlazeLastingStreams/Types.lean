-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLasting.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::draws::Draws]
    Source: 'glaze/lasting/src/draws.rs' -/
@[reducible]
def _root_.glaze_lasting.draws.Draws := moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [glaze_lasting::lanes::Prefix]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[reducible]
def _root_.glaze_lasting.lanes.Prefix := Array Std.U64 25#usize

/-- [glaze_lasting::lanes::Sponges]
    Source: 'glaze/lasting/src/lanes.rs' -/
structure lanes.Sponges (L : Std.Usize) where
  state : Array (Array Std.U64 L) 25#usize
  between : Array (Array Std.U64 L) 25#usize

/-- [glaze_lasting::member::Member]
    Source: 'glaze/lasting/src/member.rs' -/
structure member.Member where
  key : Array Std.U8 64#usize
  party : Std.Usize
  threshold : Std.Usize
  pairs : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))

/-- [glaze_lasting::pairs::Pairs]
    Source: 'glaze/lasting/src/pairs.rs' -/
structure pairs.Pairs where
  set : alloc.vec.Vec Std.Usize
  place : Std.Usize
  keys : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))

/-- [glaze_lasting::zq::many::Start]
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.many.Start := Array Std.U64 25#usize

/-- [glaze_lasting::pairs::Lanes]
    Source: 'glaze/lasting/src/pairs.rs' -/
structure pairs.Lanes where
  starts : alloc.vec.Vec zq.many.Start
  adds : alloc.vec.Vec Bool

end glaze_lasting
