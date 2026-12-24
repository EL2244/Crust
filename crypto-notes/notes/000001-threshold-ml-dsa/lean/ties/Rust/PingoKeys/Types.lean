-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Pingo.Funs
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::key::{pingo::key::Turn}::new::{closure}]
    Source: 'glaze/shared/src/key.rs' -/
@[reducible]
def _root_.pingo.key.Turn.new.closure := Unit

/-- [pingo::key::Store]
    Source: 'glaze/shared/src/key.rs' -/
structure key.Store where
  group : alloc.sync.Arc key.Group
  party : Std.Usize
  held : alloc.vec.Vec Std.U64
  seeds : alloc.vec.Vec Std.U8

/-- [pingo::keygen::Setup]
    Source: 'glaze/shared/src/keygen.rs' -/
structure keygen.Setup where
  row : params.Row
  ramp : pingo.ramp.Ramp
  did : Array Std.U8 64#usize
  keys : alloc.vec.Vec Std.U8
  seeds : alloc.vec.Vec (Std.U64 × Std.Usize)

/-- [pingo::keygen::KeyGen]
    Source: 'glaze/shared/src/keygen.rs' -/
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

/-- [pingo::keygen::Next]
    Source: 'glaze/shared/src/keygen.rs' -/
@[discriminant isize]
inductive keygen.Next where
| Send : keygen.KeyGen → alloc.vec.Vec Std.U8 → keygen.Next
| Certify :
  alloc.vec.Vec Std.U8 →
  zeroize.Zeroizing (alloc.vec.Vec Std.U8) →
  alloc.vec.Vec Std.U8 →
  keygen.Next

/-- [pingo::ramp::rests::Sums]
    Source: 'glaze/shared/src/ramp/rests.rs' -/
structure ramp.rests.Sums where
  n : Std.Usize
  party : Std.Usize
  idle : Std.Usize
  members : Std.Usize
  lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  pieces : alloc.vec.Vec Std.U64
  noises : alloc.vec.Vec Std.U64

/-- [pingo::ramp::rests::Rests]
    Source: 'glaze/shared/src/ramp/rests.rs' -/
structure ramp.rests.Rests where
  sums : ramp.rests.Sums
  scale : Std.I64
  «at» : alloc.vec.Vec Std.Usize
  low : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  high : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  outside : zeroize.Zeroizing Std.I64

end pingo
