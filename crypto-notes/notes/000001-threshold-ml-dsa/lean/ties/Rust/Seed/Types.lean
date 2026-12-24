-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

/-- [varve::count::Held]
    Source: 'varve/src/count.rs' -/
structure count.Held where
  dealer : Std.U16
  id : Array Std.U8 48#usize
  parts : alloc.vec.Vec (Array Std.U8 48#usize)
  sums : alloc.vec.Vec (alloc.vec.Vec Std.U16)
  shares : Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  passed : Std.Usize
  complaints : alloc.vec.Vec Std.U16

/-- [varve::log::Span]
    Source: 'varve/src/log.rs' -/
structure log.Span where
  «from» : Std.Usize
  «to» : Std.Usize

/-- [varve::log::Post]
    Source: 'varve/src/log.rs' -/
structure log.Post where
  sender : Std.U16
  id : Array Std.U8 48#usize
  parts : alloc.vec.Vec (Array Std.U8 48#usize)
  body : log.Span
  signature : log.Span
  part : Option log.Span
  twice : Bool

/-- [varve::deal::Sharing]
    Source: 'varve/src/deal.rs' -/
structure deal.Sharing where
  degree : Std.Usize
  len : Std.Usize
  zero : Bool

/-- [varve::deal::Frame]
    Source: 'varve/src/deal.rs' -/
structure deal.Frame where
  run : Array Std.U8 48#usize
  n : Std.Usize
  members : alloc.vec.Vec Std.U16
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  sharings : alloc.vec.Vec deal.Sharing

/-- [varve::source::Source]
    Source: 'varve/src/source.rs' -/
structure source.Source where
  seed : zeroize.Zeroizing (Array Std.U8 32#usize)
  owner : Std.U16
  context : Array Std.U8 48#usize

/-- [varve::deal::Dealt]
    Source: 'varve/src/deal.rs' -/
structure deal.Dealt where
  body : alloc.vec.Vec Std.U8
  parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  own : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))

/-- [varve::ext::SigningKey]
    Source: 'varve/src/ext.rs' -/
def _root_.varve.ext.SigningKey := mldsa.sign.SigningKey × mldsa.params.Set

/-- [varve::Abort]
    Source: 'varve/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| TooFew : Abort
| Order : Abort
| Signing : Abort

/-- [varve::setup::Keyring]
    Source: 'varve/src/setup.rs' -/
structure setup.Keyring where
  parties : alloc.vec.Vec Std.U16
  keys : alloc.vec.Vec mldsa.verify.PublicKey

/-- [varve::setup::Plan]
    Source: 'varve/src/setup.rs' -/
structure setup.Plan where
  views : Std.Usize
  spare : Std.Usize
  first : Std.Usize
  every : Std.Usize
  count : Std.Usize
  timely : Bool

/-- [varve::setup::Setup]
    Source: 'varve/src/setup.rs' -/
structure setup.Setup where
  sid : Array Std.U8 48#usize
  n : Std.Usize
  f : Std.Usize
  t : Std.Usize
  plan : setup.Plan
  keys : setup.Keyring
  encapsulation : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [varve::open::Points]
    Source: 'varve/src/open.rs' -/
structure open.Points where
  xs : alloc.vec.Vec Std.U16
  rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)
  len : Std.Usize

/-- [varve::session::Step]
    Source: 'varve/src/session.rs' -/
@[discriminant isize [1,2,3,4,5,6,7,8,9,10]]
inductive session.Step where
| Join : session.Step
| Deal : session.Step
| State : session.Step
| Answer : session.Step
| File : session.Step
| Echo : session.Step
| Coin : session.Step
| Spread : session.Step
| Gather : session.Step
| Show : session.Step

/-- [varve::session::Carry]
    Source: 'varve/src/session.rs' -/
structure session.Carry where
  sid : Array Std.U8 48#usize
  run : Array Std.U8 48#usize
  seed : source.Source
  batch : Std.Usize
  faulty : alloc.vec.Vec Std.U16
  keys : setup.Keyring
  tails : zeroize.Zeroizing (alloc.vec.Vec Std.U16)

/-- [varve::table::Row]
    Source: 'varve/src/table.rs' -/
structure table.Row where
  u : Std.Usize
  values : alloc.vec.Vec Std.U16
  head : Array Std.U8 48#usize

/-- [varve::table::Head]
    Source: 'varve/src/table.rs' -/
structure table.Head where
  sid : Array Std.U8 48#usize
  run : Array Std.U8 48#usize
  dealers : alloc.vec.Vec Std.U16
  missing : alloc.vec.Vec Std.U16
  helpers : alloc.vec.Vec Std.U16
  coin : alloc.vec.Vec Std.U16
  capsules : Array Std.U8 48#usize

/-- [varve::table::Table]
    Source: 'varve/src/table.rs' -/
structure table.Table where
  head : table.Head
  capsules : alloc.vec.Vec Std.U8
  rows : alloc.vec.Vec table.Row
  tree : alloc.vec.Vec (Array Std.U8 48#usize)

/-- [varve::session::Done]
    Source: 'varve/src/session.rs' -/
structure session.Done where
  table : varve.table.Table
  proof : alloc.vec.Vec Std.U8
  carry : Option session.Carry

/-- [varve::session::Member]
    Source: 'varve/src/session.rs' -/
structure session.Member where
  me : Std.U16
  sid : Array Std.U8 48#usize
  last : Option session.Step
  context : Array Std.U8 48#usize
  seed : source.Source
  bound : source.Source
  hedge : source.Source
  join : alloc.vec.Vec Std.U8
  roster : alloc.vec.Vec Std.U8
  signer : Option ext.SigningKey
  keys : setup.Keyring
  frame : Option deal.Frame
  dealt : Option deal.Dealt
  held : alloc.vec.Vec count.Held
  shares : alloc.vec.Vec (alloc.vec.Vec Std.U16)
  head : Option varve.table.Head
  capsules : alloc.vec.Vec Std.U8
  files : alloc.vec.Vec (alloc.vec.Vec Std.U16)
  shown : alloc.vec.Vec (alloc.vec.Vec Std.U16)
  carry : Option session.Carry
  table : Option varve.table.Table

/-- [varve::setup::Identity]
    Source: 'varve/src/setup.rs' -/
structure setup.Identity where
  signing : ext.SigningKey
  secret : Array Std.U8 64#usize
  own : Array Std.U8 32#usize

/-- [varve::setup::Listing]
    Source: 'varve/src/setup.rs' -/
structure setup.Listing where
  verifying : alloc.vec.Vec Std.U8
  encapsulation : alloc.vec.Vec Std.U8

/-- [varve::table::HashedHead]
    Source: 'varve/src/table.rs' -/
structure table.HashedHead where
  head : table.Head
  id : Array Std.U8 48#usize

/-- [varve::table::Voter]
    Source: 'varve/src/table.rs' -/
structure table.Voter where
  j : Std.U16
  sid : Array Std.U8 48#usize
  run : Array Std.U8 48#usize
  secret : zeroize.Zeroizing (Array Std.U8 32#usize)
  keys : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize))

end varve
