-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.PingoHelped.Funs
import Rust.PingoKeys.Funs
import Rust.PingoParts.Funs
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- [glaze_helped::key::{glaze_helped::key::Turn}::new::{closure}]
    Source: 'glaze/helped/src/key.rs' -/
@[reducible]
def _root_.glaze_helped.key.Turn.new.closure := Unit

/-- [glaze_helped::key::Outside]
    Source: 'glaze/helped/src/key.rs' -/
structure key.Outside where
  did : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  party : Std.Usize
  ctx : alloc.vec.Vec Std.U8
  message : alloc.vec.Vec Std.U8

/-- [glaze_helped::key::Store]
    Source: 'glaze/helped/src/key.rs' -/
structure key.Store where
  group : alloc.sync.Arc key.Group
  party : Std.Usize
  held : alloc.vec.Vec Std.U64
  seeds : alloc.vec.Vec Std.U8
  links : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [glaze_helped::pieces::Held]
    Source: 'glaze/helped/src/pieces.rs' -/
structure pieces.Held where
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  groups : Slice Std.U64
  seeds : Slice Std.U8

/-- [glaze_helped::pieces::Drawn]
    Source: 'glaze/helped/src/pieces.rs' -/
structure pieces.Drawn where
  shares : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))
  carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64)
  good : Bool

/-- [glaze_helped::keygen::Setup]
    Source: 'glaze/helped/src/keygen.rs' -/
structure keygen.Setup where
  plan : rows.Plan
  n : Std.Usize
  did : Array Std.U8 64#usize
  keys : alloc.vec.Vec Std.U8
  seeds : alloc.vec.Vec (Std.U64 × Std.Usize)
  counts : alloc.vec.Vec Std.Usize

/-- [glaze_helped::keygen::KeyGen]
    Source: 'glaze/helped/src/keygen.rs' -/
structure keygen.KeyGen where
  s : keygen.Setup
  i : Std.Usize
  round : Std.U8
  lasting : zeroize.Zeroizing (Array Std.U8 64#usize)
  run : zeroize.Zeroizing (Array Std.U8 64#usize)
  held : alloc.vec.Vec Std.U64
  dealers : alloc.vec.Vec Std.Usize
  seeds : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  sent : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
    Std.U8 32#usize)))
  own : Array Std.U8 64#usize
  listed : alloc.vec.Vec Std.U8
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  part : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  sd : zeroize.Zeroizing (Array Std.U8 64#usize)

/-- [glaze_helped::keygen::Next]
    Source: 'glaze/helped/src/keygen.rs' -/
@[discriminant isize]
inductive keygen.Next where
| Send : keygen.KeyGen → alloc.vec.Vec Std.U8 → keygen.Next
| Certify :
  alloc.vec.Vec Std.U8 →
  zeroize.Zeroizing (alloc.vec.Vec Std.U8) →
  alloc.vec.Vec Std.U8 →
  keygen.Next

/-- [glaze_helped::keygen::Relay]
    Source: 'glaze/helped/src/keygen.rs' -/
structure keygen.Relay where
  s : keygen.Setup
  round : Std.Usize

end glaze_helped
