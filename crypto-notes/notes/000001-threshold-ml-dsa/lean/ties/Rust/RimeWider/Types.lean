-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.AllLive.Funs
import Rust.Rime.Funs
import Rust.RimeParts.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

/-- [rime_wider::params::Size]
    Source: 'rime-wider/src/params.rs' -/
structure params.Size where
  size : Std.U16
  count : Std.Usize
  noise : Array (Std.U64 × Std.U64) 2#usize

/-- [rime_wider::params::Estimates]
    Source: 'rime-wider/src/params.rs' -/
inductive params.Estimates where
| Every : Std.U16 → Array Std.I64 3#usize → params.Estimates
| Family : alloc.vec.Vec params.Size → Std.U32 → params.Estimates
def _root_.rime_wider.params.Estimates.read_discriminant (x : params.Estimates) : Std.Isize :=
  match x with
  | params.Estimates.Every .. => 0#isize
  | params.Estimates.Family .. => 1#isize
instance params.Estimates.discriminant : Discriminant (params.Estimates) Std.Isize := ⟨params.Estimates.read_discriminant⟩

/-- [rime_wider::params::Test]
    Source: 'rime-wider/src/params.rs' -/
inductive params.Test where
| Matched : Std.U64 → Std.U64 → Std.U64 → alloc.vec.Vec Std.U64 → params.Test
| Own : Std.U64 → Std.U64 → Std.I64 → Std.I64 → Std.U32 → params.Test
| None : params.Test
def _root_.rime_wider.params.Test.read_discriminant (x : params.Test) : Std.Isize :=
  match x with
  | params.Test.Matched .. => 0#isize
  | params.Test.Own .. => 1#isize
  | params.Test.None .. => 2#isize
instance params.Test.discriminant : Discriminant (params.Test) Std.Isize := ⟨params.Test.read_discriminant⟩

/-- [rime_wider::params::Row]
    Source: 'rime-wider/src/params.rs' -/
structure params.Row where
  form : Std.U8
  t : Std.U16
  n : Std.U16
  f : Std.U16
  family : Std.Usize
  grid : Std.U32
  piece : Array (Std.U64 × Std.U64) 2#usize
  noise : Array (Std.U64 × Std.U64) 2#usize
  estimates : params.Estimates
  test : params.Test
  variance : Std.U64
  bits : Std.U32
  hidden : Std.U64
  attempts : Std.Usize
  proved : Bool

/-- [rime_wider::wide::Wide]
    Source: 'rime-wider/src/wide.rs' -/
@[reducible]
def _root_.rime_wider.wide.Wide := Array Std.U64 6#usize

/-- [rime_wider::Abort]
    Source: 'rime-wider/src/lib.rs' -/
inductive Abort where
| Malformed : Abort
| Coordinator : Abort
| Party : Std.U16 → Abort
| Nobody : Abort
| Check : Abort
| Refused : Abort
def _root_.rime_wider.Abort.read_discriminant (x : Abort) : Std.Isize :=
  match x with
  | Abort.Malformed .. => 0#isize
  | Abort.Coordinator .. => 1#isize
  | Abort.Party .. => 2#isize
  | Abort.Nobody .. => 3#isize
  | Abort.Check .. => 4#isize
  | Abort.Refused .. => 5#isize
instance Abort.discriminant : Discriminant (Abort) Std.Isize := ⟨Abort.read_discriminant⟩

/-- [rime_wider::group::Group]
    Source: 'rime-wider/src/group.rs' -/
structure group.Group where
  row : params.Row
  gid : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  key : mldsa.verify.PublicKey
  fraction : alloc.vec.Vec (Array Std.U32 256#usize)
  salt : Array Std.U8 64#usize
  head : Array Std.U8 64#usize
  origin : Array Std.U8 64#usize
  digests : alloc.vec.Vec Std.U8
  holders : alloc.vec.Vec Std.U64
  low : alloc.vec.Vec (Array Std.I32 256#usize)
  steer : all_live.steer.Table
  nonce : gauss.Shape
  pad : gauss.Shape
  trials : Array Std.U64 64#usize

/-- [rime_wider::coordinator::Session]
    Source: 'rime-wider/src/coordinator.rs' -/
structure coordinator.Session where
  gid : Array Std.U8 64#usize
  stage : Std.U8
  set : Std.U64
  signers : alloc.vec.Vec Std.U16
  digests : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8
  mu : Array Std.U8 64#usize
  seeds : alloc.vec.Vec Std.U8
  picks : alloc.vec.Vec all_live.steer.Pick
  passed : Std.U64
  tried : Std.U64

/-- [rime_wider::wipe::Wiped]
    Source: 'rime-wider/src/wipe.rs' -/
@[reducible]
def _root_.rime_wider.wipe.Wiped (T : Type) := T

/-- [rime_wider::pack::Reader]
    Source: 'rime-wider/src/pack.rs' -/
structure pack.Reader where
  «at» : Std.Usize
  refusal : Abort

/-- [rime_wider::keygen::Setup]
    Source: 'rime-wider/src/keygen.rs' -/
structure keygen.Setup where
  row : params.Row
  did : Array Std.U8 64#usize
  description : alloc.vec.Vec Std.U8
  holders : alloc.vec.Vec Std.U64
  places : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  counts : alloc.vec.Vec (Std.Usize × Std.Usize)

/-- [rime_wider::party::Signer]
    Source: 'rime-wider/src/party.rs' -/
structure party.Signer where
  g : group.Group
  i : Std.U16
  held : alloc.vec.Vec Std.U64
  pieces : wipe.Wiped (alloc.vec.Vec Std.I32)
  fixed : Option (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))
  «only» : Option (alloc.vec.Vec Std.U64)
  noises : alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))))
  residuals : wipe.Wiped (alloc.vec.Vec Std.I64)
  keys : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))

/-- [rime_wider::keygen::KeyGen]
    Source: 'rime-wider/src/keygen.rs' -/
structure keygen.KeyGen where
  s : keygen.Setup
  i : Std.U16
  run : wipe.Wiped (Array Std.U8 64#usize)
  kem : wipe.Wiped (Array Std.U8 64#usize)
  id : wipe.Wiped (Array Std.U8 32#usize)
  round : Std.U8
  view : Array Std.U8 64#usize
  first : Array Std.U8 64#usize
  sent : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))
  pairs : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))
  held : alloc.vec.Vec Std.Usize
  seeds : wipe.Wiped (alloc.vec.Vec Std.U8)
  coin : wipe.Wiped (Array Std.U8 32#usize)
  coins : alloc.vec.Vec (Array Std.U8 64#usize)
  cts_of : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  contributions : alloc.vec.Vec (Array Std.U8 64#usize)
  padded : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  commit_view : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  sd : wipe.Wiped (Array Std.U8 32#usize)
  body : wipe.Wiped (alloc.vec.Vec Std.U8)
  kid : Array Std.U8 64#usize
  record : alloc.vec.Vec Std.U8
  signer : Option party.Signer

/-- [rime_wider::keygen::Next]
    Source: 'rime-wider/src/keygen.rs' -/
inductive keygen.Next where
| Send : keygen.KeyGen → alloc.vec.Vec Std.U8 → keygen.Next
| Done :
  party.Signer →
  alloc.vec.Vec Std.U8 →
  alloc.vec.Vec Std.U8 →
  keygen.Next
def _root_.rime_wider.keygen.Next.read_discriminant (x : keygen.Next) : Std.Isize :=
  match x with
  | keygen.Next.Send .. => 0#isize
  | keygen.Next.Done .. => 1#isize
instance keygen.Next.discriminant : Discriminant (keygen.Next) Std.Isize := ⟨keygen.Next.read_discriminant⟩

/-- [rime_wider::keygen::Relay]
    Source: 'rime-wider/src/keygen.rs' -/
structure keygen.Relay where
  s : keygen.Setup
  row : params.Row
  round : Std.U8
  view : Array Std.U8 64#usize
  first : Array Std.U8 64#usize
  commit_view : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  contributions : alloc.vec.Vec (Array Std.U8 64#usize)
  padded : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  kid : Array Std.U8 64#usize

/-- [rime_wider::named::Heard]
    Source: 'rime-wider/src/named.rs' -/
inductive named.Heard (S : Type) (T : Type) where
| Done : T → named.Heard S T
| Back : S → Abort → named.Heard S T
def _root_.rime_wider.named.Heard.read_discriminant {S : Type} {T : Type} (x : named.Heard S T) : Std.Isize :=
  match x with
  | named.Heard.Done .. => 0#isize
  | named.Heard.Back .. => 1#isize
instance named.Heard.discriminant {S : Type} {T : Type} : Discriminant (named.Heard S T) Std.Isize := ⟨named.Heard.read_discriminant⟩

/-- [rime_wider::party::Owner]
    Source: 'rime-wider/src/party.rs' -/
structure party.Owner where
  gid : Array Std.U8 64#usize
  i : Std.U16

/-- [rime_wider::party::Committed]
    Source: 'rime-wider/src/party.rs' -/
structure party.Committed where
  owner : party.Owner
  token : wipe.Wiped (Array Std.U8 64#usize)
  nonces : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  seed : wipe.Wiped (Array Std.U8 48#usize)
  digest : Array Std.U8 64#usize

/-- [rime_wider::named::Committed]
    Source: 'rime-wider/src/named.rs' -/
structure named.Committed where
  inner : party.Committed
  «name» : Array Std.U8 16#usize

/-- [rime_wider::party::Revealed]
    Source: 'rime-wider/src/party.rs' -/
structure party.Revealed where
  c : party.Committed
  signers : alloc.vec.Vec Std.U16
  set : Std.U64
  mu : Array Std.U8 64#usize
  session : Array Std.U8 64#usize
  digests : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8

/-- [rime_wider::named::Revealed]
    Source: 'rime-wider/src/named.rs' -/
structure named.Revealed where
  inner : party.Revealed

/-- [rime_wider::party::Flagged]
    Source: 'rime-wider/src/party.rs' -/
structure party.Flagged where
  owner : party.Owner
  label : Array Std.U8 64#usize
  signers : alloc.vec.Vec Std.U16
  nonces : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  share : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))
  picks : alloc.vec.Vec (Option all_live.steer.Pick)
  bits : wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_wider::named::Flagged]
    Source: 'rime-wider/src/named.rs' -/
structure named.Flagged where
  inner : party.Flagged
  session : Array Std.U8 64#usize
  set : Std.U64

/-- [rime_wider::named::Session]
    Source: 'rime-wider/src/named.rs' -/
structure named.Session where
  inner : coordinator.Session
  «name» : Array Std.U8 16#usize
  session : Array Std.U8 64#usize

/-- [rime_wider::params::Cover]
    Source: 'rime-wider/src/params.rs' -/
inductive params.Cover where
| Theorem : params.Cover
| Groups : params.Cover
| Outside : params.Cover
def _root_.rime_wider.params.Cover.read_discriminant (x : params.Cover) : Std.Isize :=
  match x with
  | params.Cover.Theorem .. => 0#isize
  | params.Cover.Groups .. => 1#isize
  | params.Cover.Outside .. => 2#isize
instance params.Cover.discriminant : Discriminant (params.Cover) Std.Isize := ⟨params.Cover.read_discriminant⟩

end rime_wider
