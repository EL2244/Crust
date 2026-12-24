-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_key_timelock

/-- [own_key_timelock::Reading]
    Source: 'own-key-timelock/src/lib.rs' -/
@[discriminant isize]
inductive Reading where
| Plain : Reading
| Deciding : Reading

/-- [own_key_timelock::Verdict]
    Source: 'own-key-timelock/src/lib.rs' -/
@[discriminant isize]
inductive Verdict where
| Accept : Array Std.U8 32#usize → Verdict
| Refuse : Verdict
| Wait : Verdict

/-- [own_key_timelock::Head]
    Source: 'own-key-timelock/src/lib.rs' -/
structure Head where
  w : Array Std.U8 32#usize
  v : Array Std.U8 64#usize

/-- [own_key_timelock::table::Entry]
    Source: 'own-key-timelock/src/table.rs' -/
structure table.Entry where
  key : Array Std.U8 1568#usize
  digest : Array Std.U8 32#usize

/-- [own_key_timelock::table::Table]
    Source: 'own-key-timelock/src/table.rs' -/
structure table.Table where
  cx : Array Std.U8 64#usize
  salt : Array Std.U8 32#usize
  entry : alloc.vec.Vec (Option table.Entry)
  slots : Std.Usize
  t : Std.Usize
  d : Array Std.U8 64#usize

/-- [own_key_timelock::Slot]
    Source: 'own-key-timelock/src/lib.rs' -/
structure Slot where
  c : Array Std.U8 1568#usize
  e : Array Std.U16 21#usize
  h : Array Std.U8 32#usize

/-- [own_key_timelock::Found]
    Source: 'own-key-timelock/src/lib.rs' -/
structure Found where
  x : alloc.vec.Vec Std.U16
  y : alloc.vec.Vec (Array Std.U16 21#usize)
  failed : Std.Usize

/-- [own_key_timelock::table::Rule]
    Source: 'own-key-timelock/src/table.rs' -/
@[discriminant isize]
inductive table.Rule where
| InView : table.Rule
| Late : table.Rule

/-- [own_key_timelock::table::Vote]
    Source: 'own-key-timelock/src/table.rs' -/
@[discriminant isize]
inductive table.Vote where
| Notarize : table.Vote
| Nullify : table.Vote
| Finalize : table.Vote

/-- [own_key_timelock::table::Epoch]
    Source: 'own-key-timelock/src/table.rs' -/
structure table.Epoch where
  chain : Array Std.U8 32#usize
  number : Std.U64
  committee : Array Std.U8 64#usize
  n : Std.Usize
  rule : table.Rule

end own_key_timelock
