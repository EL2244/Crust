-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Pingo.Funs
import Rust.PingoKeys.Funs
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::key::bound::Form]
    Source: 'glaze/shared/src/key/bound.rs' -/
inductive key.bound.Form where
| Bound : key.bound.Form
| Late : key.bound.Form
def _root_.pingo.key.bound.Form.read_discriminant (x : key.bound.Form) : Std.Isize :=
  match x with
  | key.bound.Form.Bound .. => 0#isize
  | key.bound.Form.Late .. => 1#isize
instance key.bound.Form.discriminant : Discriminant (key.bound.Form) Std.Isize := ⟨key.bound.Form.read_discriminant⟩

/-- [pingo::key::bound::Group]
    Source: 'glaze/shared/src/key/bound.rs' -/
structure key.bound.Group where
  inner : alloc.sync.Arc key.Group
  form : key.bound.Form

/-- [pingo::key::bound::Store]
    Source: 'glaze/shared/src/key/bound.rs' -/
structure key.bound.Store where
  inner : key.Store
  form : key.bound.Form
  build : Array Std.U8 32#usize

/-- [pingo::key::bound::Key]
    Source: 'glaze/shared/src/key/bound.rs' -/
structure key.bound.Key where
  inner : alloc.sync.Arc key.Key
  form : key.bound.Form
  build : Array Std.U8 32#usize

/-- [pingo::keygen::bound::KeyGen]
    Source: 'glaze/shared/src/keygen/bound.rs' -/
structure keygen.bound.KeyGen where
  run : keygen.KeyGen
  gates : zeroize.Zeroizing (Array Std.U8 32#usize)

/-- [pingo::keygen::bound::Next]
    Source: 'glaze/shared/src/keygen/bound.rs' -/
inductive keygen.bound.Next where
| Send : keygen.bound.KeyGen → alloc.vec.Vec Std.U8 → keygen.bound.Next
| Certify :
  alloc.vec.Vec Std.U8 →
  zeroize.Zeroizing (alloc.vec.Vec Std.U8) →
  alloc.vec.Vec Std.U8 →
  keygen.bound.Next
def _root_.pingo.keygen.bound.Next.read_discriminant (x : keygen.bound.Next) : Std.Isize :=
  match x with
  | keygen.bound.Next.Send .. => 0#isize
  | keygen.bound.Next.Certify .. => 1#isize
instance keygen.bound.Next.discriminant : Discriminant (keygen.bound.Next) Std.Isize := ⟨keygen.bound.Next.read_discriminant⟩

/-- [pingo::session::bound::Sealed]
    Source: 'glaze/shared/src/session/bound.rs' -/
structure session.bound.Sealed where
  kept : session.Proved
  rest : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128)
  leaf : Array Std.U8 64#usize
  good : zeroize.Zeroizing Std.U8

/-- [pingo::session::bound::Early]
    Source: 'glaze/shared/src/session/bound.rs' -/
structure session.bound.Early where
  mask : seeds.Known
  nodes : alloc.vec.Vec (Array Std.U8 64#usize)
  radii : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 16#usize))

/-- [pingo::session::bound::Block]
    Source: 'glaze/shared/src/session/bound.rs' -/
inductive session.bound.Block where
| Idle : session.bound.Block
| Approved : Array Std.U8 64#usize → session.bound.Block
| Passed : Array Std.U8 64#usize → Std.Usize → session.bound.Block
| Rooted : session.bound.Early → session.bound.Block
| Committed : session.bound.Early → session.Drawn → session.bound.Block
| Bound :
  session.bound.Early →
  session.Drawn →
  session.Bound →
  session.bound.Block
| Scored :
  session.bound.Early →
  session.Drawn →
  Array Std.U8 64#usize →
  session.Scored →
  session.bound.Block
| Sealed : session.bound.Sealed → session.bound.Block
| Used : session.bound.Block
def _root_.pingo.session.bound.Block.read_discriminant (x : session.bound.Block) : Std.Isize :=
  match x with
  | session.bound.Block.Idle .. => 0#isize
  | session.bound.Block.Approved .. => 1#isize
  | session.bound.Block.Passed .. => 2#isize
  | session.bound.Block.Rooted .. => 3#isize
  | session.bound.Block.Committed .. => 4#isize
  | session.bound.Block.Bound .. => 5#isize
  | session.bound.Block.Scored .. => 6#isize
  | session.bound.Block.Sealed .. => 7#isize
  | session.bound.Block.Used .. => 8#isize
instance session.bound.Block.discriminant : Discriminant (session.bound.Block) Std.Isize := ⟨session.bound.Block.read_discriminant⟩

/-- [pingo::session::bound::Pool]
    Source: 'glaze/shared/src/session/bound.rs' -/
structure session.bound.Pool where
  plain : session.Pool
  blocks : alloc.vec.Vec session.bound.Block
  late : Bool
  waiting : Option session.Stage

end pingo
