-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.OwnKeys.Funs
import Rust.MldsaListed.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_key_timelock

variable [X : own_key_timelock.Ext]

/-- [own_key_timelock::board::Cutoffs]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Cutoffs where
  plan : Std.U64
  digests : Std.U64
  salt : Std.U64
  keys : Std.U64

/-- [own_key_timelock::board::Plan]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Plan where
  epoch : table.Epoch
  set : mldsa.params.Set
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  views : alloc.vec.Vec Std.U64
  cutoffs : board.Cutoffs
  seeded : Bool
  digests : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [own_key_timelock::board::Place]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Place where
  height : Std.U64
  index : Std.U64

/-- [own_key_timelock::board::Batch]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Batch where
  items : alloc.vec.Vec Std.U8
  message : Array Std.U8 64#usize

/-- [own_key_timelock::board::Digests]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Digests where
  plan : board.Plan
  seen : alloc.vec.Vec board.Place

/-- [own_key_timelock::board::Keys]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Keys where
  plan : board.Plan
  salt : Option (Array Std.U8 32#usize)
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  seen : alloc.vec.Vec board.Place

/-- [own_key_timelock::board::NoKeys]
    Source: 'own-key-timelock/src/board.rs' -/
@[discriminant isize]
inductive board.NoKeys where
| NotDue : board.NoKeys
| Root : board.NoKeys

/-- [own_key_timelock::board::Planned]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Planned where
  table : own_key_timelock.table.Table
  rule : own_key_timelock.table.Rule

/-- [own_key_timelock::board::Board]
    Source: 'own-key-timelock/src/board.rs' -/
structure board.Board where
  number : Std.U64
  rule : table.Rule
  n : Std.Usize
  views : alloc.vec.Vec Std.U64
  tables : alloc.vec.Vec (Option board.Planned)

end own_key_timelock
