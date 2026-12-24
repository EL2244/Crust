-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Seed.Funs
import Rust.VarveKeys.Funs
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

/-- [chain_epochs::rules::Params]
    Source: 'epochs/src/rules.rs' -/
structure chain_epochs.rules.Params where
  length : Std.U64
  refresh : Std.U64
  quiet : Std.U64
  extra : Std.Usize
  distinct : Bool
  labelled : Bool
  addressed : Bool
  form : Std.U32
  max_members : Std.Usize
  max_items : Std.Usize
  max_payload : Std.Usize

/-- [chain_prepared::board::Post]
    Source: 'prepared/src/board.rs' -/
structure board.Post where
  step : Std.U8
  size : Std.U32
  digest : Array Std.U8 48#usize

/-- [chain_prepared::board::Place]
    Source: 'prepared/src/board.rs' -/
structure board.Place where
  post : board.Post
  heads : Std.U128
  owed : Std.U128
  «show» : Option (Std.U32 × (Array Std.U8 48#usize))
  bundles : Std.U128

/-- [chain_prepared::board::Entry]
    Source: 'prepared/src/board.rs' -/
@[discriminant isize]
inductive board.Entry where
| Post : Std.U16 → Std.U16 → board.Post → bytes.bytes.Bytes → board.Entry
| Heads :
  Std.U16 →
  Std.U16 →
  Std.U128 →
  Std.U128 →
  bytes.bytes.Bytes →
  board.Entry
| Show :
  Std.U16 →
  Std.U16 →
  Std.U32 →
  Array Std.U8 48#usize →
  bytes.bytes.Bytes →
  board.Entry
| Bundles : Std.U16 → Std.U16 → Std.U128 → bytes.bytes.Bytes → board.Entry
| Root :
  Array Std.U8 48#usize →
  bytes.bytes.Bytes →
  bytes.bytes.Bytes →
  board.Entry

/-- [chain_prepared::board::Stage]
    Source: 'prepared/src/board.rs' -/
@[discriminant isize]
inductive board.Stage where
| Posts : board.Stage
| Heads : board.Stage
| Shows : board.Stage
| Bundles : board.Stage

/-- [chain_prepared::board::Roots]
    Source: 'prepared/src/board.rs' -/
structure board.Roots where
  table : Option (Array Std.U8 48#usize)
  size : Std.U32
  keys : Option (Array Std.U8 48#usize)

/-- [chain_prepared::board::Record]
    Source: 'prepared/src/board.rs' -/
structure board.Record where
  view : Std.U64
  parent : Std.U64
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)
  next : board.Roots
  entries : alloc.vec.Vec board.Entry

/-- [chain_prepared::board::Test]
    Source: 'prepared/src/board.rs' -/
@[discriminant isize]
inductive board.Test where
| Any : board.Test
| Bound : board.Test
| Parted : board.Test
| HeadLacks : board.Test
| Stands : board.Test
| Owes : board.Test
| Unshown : board.Test
| Shown : board.Test
| BundleLacks : board.Test
| Counts : board.Test

/-- [chain_prepared::board::Next]
    Source: 'prepared/src/board.rs' -/
@[discriminant isize]
inductive board.Next where
| Wait : board.Next
| Enter : board.Stage → board.Next
| Close : board.Next

/-- [chain_prepared::board::Session]
    Source: 'prepared/src/board.rs' -/
structure board.Session where
  setup : alloc.sync.Arc varve.setup.Setup
  round : Std.U16
  stage : board.Stage
  since : Std.U64
  participants : Std.U128
  steps : alloc.vec.Vec Std.U8
  posts : alloc.vec.Vec (Option board.Place)
  readers : Std.U128
  named : Std.U16
  roots : board.Roots
  closed : Option (alloc.sync.Arc (alloc.vec.Vec (Option board.Place)))

/-- [chain_prepared::board::Board]
    Source: 'prepared/src/board.rs' -/
structure board.Board where
  running : board.Roots
  session : Option board.Session

/-- [chain_prepared::journal::Journal]
    Source: 'prepared/src/journal.rs' -/
structure journal.Journal where
  «at» : Std.U64
  board : alloc.vec.Vec Std.U8
  seen : Std.U64

/-- [chain_prepared::journal::Pick]
    Source: 'prepared/src/journal.rs' -/
@[discriminant isize]
inductive journal.Pick where
| Before : journal.Pick
| After : journal.Pick
| First : journal.Pick
| Lost : journal.Pick

end chain_prepared
