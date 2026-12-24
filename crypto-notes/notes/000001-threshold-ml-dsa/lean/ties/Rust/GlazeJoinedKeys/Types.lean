-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeJoined.Funs
import Rust.GlazeDealer.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::steer::Ball]
    Source: 'glaze/joined/src/steer.rs' -/
structure steer.Ball where
  c : Array Std.I8 768#usize
  powers : Array Std.U16 64#usize
  count : Std.Usize

/-- [glaze_joined::steer::Pick]
    Source: 'glaze/joined/src/steer.rs' -/
structure steer.Pick where
  offset : alloc.vec.Vec (Array Std.I64 256#usize)
  w1 : alloc.vec.Vec (Array Std.U32 256#usize)
  c_tilde : Array Std.U8 64#usize
  c : Array Std.I64 256#usize
  score : Std.U64

/-- [glaze_joined::install::Installed]
    Source: 'glaze/joined/src/install.rs' -/
structure install.Installed where
  tr : Array Std.U8 64#usize
  t0 : alloc.vec.Vec (Array Std.I64 256#usize)
  table : steer.Table
  «name» : Array Std.U8 65#usize
  form : glaze_joined.form.Form
  passed : glaze.centred.Passed

/-- [glaze_joined::keys::List]
    Source: 'glaze/joined/src/keys.rs' -/
structure keys.List where
  form : glaze_joined.form.Form
  rows : alloc.vec.Vec Std.U8
  sets : alloc.vec.Vec Std.U32

/-- [glaze_joined::keys::Entry]
    Source: 'glaze/joined/src/keys.rs' -/
structure keys.Entry where
  id : Std.Usize
  row : Std.U8
  form : glaze_joined.form.Form
  set : alloc.vec.Vec Std.Usize
  share : alloc.vec.Vec (Array Std.I64 256#usize)
  rest : alloc.vec.Vec (Array Std.I64 256#usize)
  scale : Std.I64
  kappa : Array Std.I32 128#usize
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  digest : Array Std.U8 64#usize

/-- [glaze_joined::keys::Dealing]
    Source: 'glaze/joined/src/keys.rs' -/
@[discriminant isize]
inductive keys.Dealing where
| Unsupported : keys.Dealing
| Check : glaze.key.KeyCheck → keys.Dealing

/-- [glaze_joined::keys::Load]
    Source: 'glaze/joined/src/keys.rs' -/
@[discriminant isize]
inductive keys.Load where
| Unlisted : keys.Load
| Faulty : keys.Load
| Damaged : keys.Load

/-- [glaze_joined::keys::open_entry::{closure}]
    Source: 'glaze/joined/src/keys.rs' -/
@[reducible]
def _root_.glaze_joined.keys.open_entry.closure := Unit

end glaze_joined
