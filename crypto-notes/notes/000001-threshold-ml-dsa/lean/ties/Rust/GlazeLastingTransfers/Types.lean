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
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::setup::transfers::Handed]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
structure setup.transfers.Handed where
  wide : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  other : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)

/-- [glaze_lasting::setup::transfers::Run]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
structure setup.transfers.Run where
  trees : glaze_lasting.trees.Names
  leaf : lanes.Prefix
  bits : lanes.Prefix
  out : lanes.Prefix
  fields : alloc.vec.Vec Std.U8
  size : Std.Usize

/-- [glaze_lasting::setup::transfers::Chooser]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
structure setup.transfers.Chooser where
  run : setup.transfers.Run
  choices : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  columns : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [glaze_lasting::setup::transfers::Holder]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
structure setup.transfers.Holder where
  run : setup.transfers.Run
  digits : moulin_core.secret.Secret (alloc.vec.Vec Std.U16)
  columns : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  seed : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [glaze_lasting::setup::transfers::Pair]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
structure setup.transfers.Pair where
  «name» : Array Std.U8 64#usize
  own : Std.Usize
  partner : Std.Usize
  grower : Bool
  count : Std.Usize
  next : Std.Usize
  handed : Option setup.transfers.Handed
  under : Option ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  chooser : Option setup.transfers.Chooser
  holder : Option setup.transfers.Holder
  sending : Option (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  receiving : Option ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))

end glaze_lasting
