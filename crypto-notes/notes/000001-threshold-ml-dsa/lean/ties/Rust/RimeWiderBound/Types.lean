-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.RimeWider.Funs
import Rust.RimeParts.Funs
import Rust.RimeWiderBound.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Bound]

/-- [rime_wider::keygen::bound::KeyGen]
    Source: 'rime-wider/src/keygen/bound.rs' -/
@[reducible]
def _root_.rime_wider.keygen.bound.KeyGen := keygen.KeyGen

/-- [rime_wider::named::bound::Signer]
    Source: 'rime-wider/src/named/bound.rs' -/
@[reducible]
def _root_.rime_wider.named.bound.Signer := party.Signer

/-- [rime_wider::keygen::bound::Next]
    Source: 'rime-wider/src/keygen/bound.rs' -/
inductive keygen.bound.Next where
| Send : keygen.bound.KeyGen → alloc.vec.Vec Std.U8 → keygen.bound.Next
| Done :
  named.bound.Signer →
  alloc.vec.Vec Std.U8 →
  alloc.vec.Vec Std.U8 →
  keygen.bound.Next
def _root_.rime_wider.keygen.bound.Next.read_discriminant (x : keygen.bound.Next) : Std.Isize :=
  match x with
  | keygen.bound.Next.Send .. => 0#isize
  | keygen.bound.Next.Done .. => 1#isize
instance keygen.bound.Next.discriminant : Discriminant (keygen.bound.Next) Std.Isize := ⟨keygen.bound.Next.read_discriminant⟩

/-- [rime_wider::named::bound::Group]
    Source: 'rime-wider/src/named/bound.rs' -/
@[reducible]
def _root_.rime_wider.named.bound.Group := group.Group

/-- [rime_wider::party::bound::Offered]
    Source: 'rime-wider/src/party/bound.rs' -/
structure party.bound.Offered where
  owner : party.Owner
  secret : wipe.Wiped (Array Std.U8 64#usize)
  handle : Array Std.U8 48#usize

/-- [rime_wider::named::bound::Offered]
    Source: 'rime-wider/src/named/bound.rs' -/
structure named.bound.Offered where
  inner : party.bound.Offered
  «name» : Array Std.U8 16#usize

/-- [rime_wider::party::bound::Listed]
    Source: 'rime-wider/src/party/bound.rs' -/
structure party.bound.Listed where
  c : party.Committed
  set : Std.U64
  signers : alloc.vec.Vec Std.U16
  handles : alloc.vec.Vec Std.U8

/-- [rime_wider::named::bound::Committed]
    Source: 'rime-wider/src/named/bound.rs' -/
structure named.bound.Committed where
  inner : party.bound.Listed
  «name» : Array Std.U8 16#usize

/-- [rime_wider::named::bound::Revealed]
    Source: 'rime-wider/src/named/bound.rs' -/
structure named.bound.Revealed where
  inner : party.Revealed

/-- [rime_wider::named::bound::Session]
    Source: 'rime-wider/src/named/bound.rs' -/
structure named.bound.Session where
  gid : Array Std.U8 64#usize
  set : Std.U64
  signers : alloc.vec.Vec Std.U16
  «name» : Array Std.U8 16#usize
  handles : alloc.vec.Vec Std.U8
  inner : Option coordinator.Session
  session : Array Std.U8 64#usize

end rime_wider
