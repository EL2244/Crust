-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.RimeEarned.Funs
import Rust.RimeEarnedHeld.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::record::Record]
    Source: 'rime-earned/src/groups/record.rs' -/
structure groups.record.Record where
  «class» : groups.class.Class
  bytes : alloc.vec.Vec Std.U8
  run : Bool

/-- [rime_earned::groups::describe::Description]
    Source: 'rime-earned/src/groups/describe.rs' -/
structure groups.describe.Description where
  bytes : alloc.vec.Vec Std.U8
  «class» : groups.class.Class
  did : Array Std.U8 64#usize
  dealt : Bool

/-- [rime_earned::groups::deal::Deal]
    Source: 'rime-earned/src/groups/deal.rs' -/
structure groups.deal.Deal where
  d : groups.describe.Description
  signing : capped.wipe.Wiped (Array Std.U8 32#usize)
  key : capped.wipe.Wiped (Array Std.U8 64#usize)
  links : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  source : groups.copies.Source
  record : groups.record.Record
  bodies : alloc.vec.Vec groups.store.Body
  guard : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::groups::deal::Drawn]
    Source: 'rime-earned/src/groups/deal.rs' -/
structure groups.deal.Drawn where
  sid : Array Std.U8 64#usize
  i : Std.Usize
  digest : capped.wipe.Wiped (Array Std.U8 64#usize)

/-- [rime_earned::groups::deal::Dealt]
    Source: 'rime-earned/src/groups/deal.rs' -/
structure groups.deal.Dealt where
  kid : Array Std.U8 64#usize
  record : alloc.vec.Vec Std.U8
  parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [rime_earned::groups::deal::Taken]
    Source: 'rime-earned/src/groups/deal.rs' -/
structure groups.deal.Taken where
  kid : Array Std.U8 64#usize
  i : Std.U16
  string : capped.wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_earned::groups::deal::Receiver]
    Source: 'rime-earned/src/groups/deal.rs' -/
structure groups.deal.Receiver where
  d : groups.describe.Description
  i : Std.Usize
  dz : capped.wipe.Wiped (Array Std.U8 64#usize)
  ek : alloc.vec.Vec Std.U8

/-- [rime_earned::groups::deal::NotTaken]
    Source: 'rime-earned/src/groups/deal.rs' -/
inductive groups.deal.NotTaken where
| Stays : groups.deal.Receiver → Abort → groups.deal.NotTaken
| Ended : Abort → groups.deal.NotTaken
def _root_.rime_earned.groups.deal.NotTaken.read_discriminant (x : groups.deal.NotTaken) : Std.Isize :=
  match x with
  | groups.deal.NotTaken.Stays .. => 0#isize
  | groups.deal.NotTaken.Ended .. => 1#isize
instance groups.deal.NotTaken.discriminant : Discriminant (groups.deal.NotTaken) Std.Isize := ⟨groups.deal.NotTaken.read_discriminant⟩

/-- [rime_earned::groups::describe::Use]
    Source: 'rime-earned/src/groups/describe.rs' -/
inductive groups.describe.Use where
| Runs : groups.describe.Use
| Deal : alloc.vec.Vec Std.U8 → groups.describe.Use
def _root_.rime_earned.groups.describe.Use.read_discriminant (x : groups.describe.Use) : Std.Isize :=
  match x with
  | groups.describe.Use.Runs .. => 0#isize
  | groups.describe.Use.Deal .. => 1#isize
instance groups.describe.Use.discriminant : Discriminant (groups.describe.Use) Std.Isize := ⟨groups.describe.Use.read_discriminant⟩

/-- [rime_earned::groups::public::Reader]
    Source: 'rime-earned/src/groups/public.rs' -/
structure groups.public.Reader where
  «at» : Std.Usize

/-- [rime_earned::groups::public::Relay]
    Source: 'rime-earned/src/groups/public.rs' -/
structure groups.public.Relay where
  d : groups.describe.Description
  seen : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  parcels : alloc.vec.Vec Std.Usize

/-- [rime_earned::groups::run::Link]
    Source: 'rime-earned/src/groups/run.rs' -/
structure groups.run.Link where
  ct : alloc.vec.Vec Std.U8
  ss : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::groups::run::KeyGen]
    Source: 'rime-earned/src/groups/run.rs' -/
structure groups.run.KeyGen where
  d : groups.describe.Description
  i : Std.Usize
  round : Std.U8
  kem : capped.wipe.Wiped (Array Std.U8 64#usize)
  run : capped.wipe.Wiped (Array Std.U8 64#usize)
  identity : capped.wipe.Wiped (Array Std.U8 32#usize)
  hedge : capped.wipe.Wiped (Array Std.U8 32#usize)
  held : alloc.vec.Vec Std.U32
  dealers : alloc.vec.Vec Std.Usize
  seeds : groups.copies.Seeds
  sent : alloc.vec.Vec groups.run.Link
  roots : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize))
  own : Array Std.U8 64#usize
  listed : alloc.vec.Vec Std.U8
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  sums : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  share : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))
  drawn : capped.wipe.Wiped (Array Std.U8 64#usize)
  opening : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  guard : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::groups::run::Certified]
    Source: 'rime-earned/src/groups/run.rs' -/
structure groups.run.Certified where
  kid : Array Std.U8 64#usize
  i : Std.U16
  string : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  message : alloc.vec.Vec Std.U8

/-- [rime_earned::groups::run::Next]
    Source: 'rime-earned/src/groups/run.rs' -/
inductive groups.run.Next where
| Round : groups.run.KeyGen → alloc.vec.Vec Std.U8 → groups.run.Next
| Certified : groups.run.Certified → groups.run.Next
def _root_.rime_earned.groups.run.Next.read_discriminant (x : groups.run.Next) : Std.Isize :=
  match x with
  | groups.run.Next.Round .. => 0#isize
  | groups.run.Next.Certified .. => 1#isize
instance groups.run.Next.discriminant : Discriminant (groups.run.Next) Std.Isize := ⟨groups.run.Next.read_discriminant⟩

/-- [rime_earned::groups::run::Kept]
    Source: 'rime-earned/src/groups/run.rs' -/
@[reducible]
def _root_.rime_earned.groups.run.Kept := capped.wipe.Wiped (alloc.vec.Vec Std.U8)

end rime_earned
