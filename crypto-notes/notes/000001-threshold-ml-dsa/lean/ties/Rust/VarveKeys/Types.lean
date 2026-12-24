-- Written by code/translate.sh from the crate varve-keys. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Seed.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_keys

/-- [varve_keys::batch::Step]
    Source: 'varve-keys/src/batch.rs' -/
@[discriminant isize [17,18,19,20,21,22,23,24,25,26,27]]
inductive batch.Step where
| Join : batch.Step
| Deal : batch.Step
| State : batch.Step
| Spread : batch.Step
| Gather : batch.Step
| Decide : batch.Step
| Reveal : batch.Step
| Digits : batch.Step
| SpreadKeys : batch.Step
| GatherKeys : batch.Step
| Show : batch.Step

/-- [varve_keys::key::Key]
    Source: 'varve-keys/src/key.rs' -/
structure key.Key where
  sid : Array Std.U8 48#usize
  run : Array Std.U8 48#usize
  view : Std.Usize
  ek : alloc.vec.Vec Std.U8
  offset : alloc.vec.Vec Std.U16

/-- [varve_keys::key::Keys]
    Source: 'varve-keys/src/key.rs' -/
structure key.Keys where
  sid : Array Std.U8 48#usize
  run : Array Std.U8 48#usize
  keys : alloc.vec.Vec (Option key.Key)
  tree : alloc.vec.Vec (Array Std.U8 48#usize)

/-- [varve_keys::batch::End]
    Source: 'varve-keys/src/batch.rs' -/
@[discriminant isize]
inductive batch.End where
| Keys : key.Keys → alloc.vec.Vec Std.U8 → batch.End
| Void :
  alloc.vec.Vec Std.U16 →
  alloc.vec.Vec Std.U16 →
  varve.session.Carry →
  batch.End

/-- [varve_keys::blame::Seen]
    Source: 'varve-keys/src/blame.rs' -/
structure blame.Seen where
  step : Std.U8
  sender : Std.U16
  id : Array Std.U8 48#usize
  body : alloc.vec.Vec Std.U8
  twice : Bool

/-- [varve_keys::blame::Record]
    Source: 'varve-keys/src/blame.rs' -/
@[reducible]
def _root_.varve_keys.blame.Record := alloc.vec.Vec blame.Seen

/-- [varve_keys::batch::Member]
    Source: 'varve-keys/src/batch.rs' -/
structure batch.Member where
  me : Std.U16
  last : Option batch.Step
  context : Array Std.U8 48#usize
  base : Array Std.U8 48#usize
  run : Array Std.U8 48#usize
  table_root : Array Std.U8 48#usize
  active : alloc.vec.Vec Std.U16
  seed : varve.source.Source
  hedge : varve.source.Source
  frame : Option varve.deal.Frame
  own : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  held : alloc.vec.Vec varve.count.Held
  counted : Array Std.U8 48#usize
  values : zeroize.Zeroizing (alloc.vec.Vec Std.U16)
  squares : alloc.vec.Vec Std.U16
  ranks : alloc.vec.Vec Std.Usize
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)
  carry : varve.session.Carry
  signer : Option varve.ext.SigningKey
  record : blame.Record
  keys : Option key.Keys

/-- [varve_keys::blame::Found]
    Source: 'varve-keys/src/blame.rs' -/
structure blame.Found where
  named : alloc.vec.Vec Std.U16
  silent : alloc.vec.Vec Std.U16
  absent : alloc.vec.Vec Std.U16

/-- [varve_keys::blame::True]
    Source: 'varve-keys/src/blame.rs' -/
structure blame.True where
  dealt : varve.deal.Dealt
  digests : alloc.vec.Vec (Array Std.U8 48#usize)

/-- [varve_keys::key::Opened]
    Source: 'varve-keys/src/key.rs' -/
structure key.Opened where
  key : varve_keys.key.Key
  dk : alloc.vec.Vec Std.U8

end varve_keys
