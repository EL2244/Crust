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

/-- [rime_earned::pieces::check::Entry]
    Source: 'rime-earned/src/pieces/check.rs' -/
@[reducible]
def _root_.rime_earned.pieces.check.Entry := Array Std.I32 8#usize

/-- [rime_earned::pieces::check::Pair]
    Source: 'rime-earned/src/pieces/check.rs' -/
structure pieces.check.Pair where
  plus : alloc.vec.Vec Std.U8
  minus : alloc.vec.Vec Std.U8
  auto : Array Std.I32 128#usize
  sets : Array Std.U8 287#usize

/-- [rime_earned::pieces::check::Sampled]
    Source: 'rime-earned/src/pieces/check.rs' -/
structure pieces.check.Sampled where
  row : params.Row
  key : capped.wipe.Wiped (Array Std.U8 32#usize)
  label : Array Std.U8 64#usize
  rests : Std.Usize
  bad : capped.wipe.Wiped Std.U32
  gram : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize))
  two : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry)

/-- [rime_earned::pieces::check::Tally]
    Source: 'rime-earned/src/pieces/check.rs' -/
structure pieces.check.Tally where
  label : Array Std.U8 64#usize
  «from» : Std.U64
  «to» : Std.U64
  hits : capped.wipe.Wiped (alloc.vec.Vec Std.U64)

/-- [rime_earned::pieces::describe::Description]
    Source: 'rime-earned/src/pieces/describe.rs' -/
structure pieces.describe.Description where
  bytes : alloc.vec.Vec Std.U8
  row : params.Row
  did : Array Std.U8 64#usize

/-- [rime_earned::pieces::transcript::Transcript]
    Source: 'rime-earned/src/pieces/transcript.rs' -/
structure pieces.transcript.Transcript where
  d : pieces.describe.Description
  holders : alloc.vec.Vec Std.U64
  round : Std.U8
  view : Array Std.U8 64#usize
  first : Array Std.U8 64#usize
  fourth : Array Std.U8 64#usize
  pledges : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  commitments : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  salt : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  record : alloc.vec.Vec Std.U8
  kid : Array Std.U8 64#usize

/-- [rime_earned::pieces::keygen::KeyGen]
    Source: 'rime-earned/src/pieces/keygen.rs' -/
structure pieces.keygen.KeyGen where
  run : pieces.transcript.Transcript
  seed : capped.wipe.Wiped (Array Std.U8 64#usize)
  i : Std.U16
  root : capped.wipe.Wiped (Array Std.U8 64#usize)
  pairs : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  held : alloc.vec.Vec Std.Usize
  seeds : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  opening : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  mine : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  pledge : Array Std.U8 64#usize
  guard : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::pieces::keygen::Pending]
    Source: 'rime-earned/src/pieces/keygen.rs' -/
structure pieces.keygen.Pending where
  run : pieces.keygen.KeyGen
  message : capped.wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_earned::pieces::keygen::Certified]
    Source: 'rime-earned/src/pieces/keygen.rs' -/
structure pieces.keygen.Certified where
  gid : Array Std.U8 64#usize
  mark : Array Std.U8 64#usize
  store : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  message : capped.wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_earned::pieces::keygen::Search]
    Source: 'rime-earned/src/pieces/keygen.rs' -/
structure pieces.keygen.Search where
  run : pieces.keygen.KeyGen
  g : group.Group
  sampled : pieces.check.Sampled
  drawn : capped.wipe.Wiped (Array Std.U8 64#usize)

/-- [rime_earned::pieces::keygen::Next]
    Source: 'rime-earned/src/pieces/keygen.rs' -/
inductive pieces.keygen.Next where
| Round : pieces.keygen.Pending → pieces.keygen.Next
| Check : pieces.keygen.Search → pieces.keygen.Next
| Certified : pieces.keygen.Certified → pieces.keygen.Next
| Back : pieces.keygen.KeyGen → Abort → pieces.keygen.Next
def _root_.rime_earned.pieces.keygen.Next.read_discriminant (x : pieces.keygen.Next) : Std.Isize :=
  match x with
  | pieces.keygen.Next.Round .. => 0#isize
  | pieces.keygen.Next.Check .. => 1#isize
  | pieces.keygen.Next.Certified .. => 2#isize
  | pieces.keygen.Next.Back .. => 3#isize
instance pieces.keygen.Next.discriminant : Discriminant (pieces.keygen.Next) Std.Isize := ⟨pieces.keygen.Next.read_discriminant⟩

/-- [rime_earned::pieces::transcript::Entry]
    Source: 'rime-earned/src/pieces/transcript.rs' -/
structure pieces.transcript.Entry where
  body : alloc.vec.Vec Std.U8
  sig : alloc.vec.Vec Std.U8

/-- [rime_earned::pieces::keygen::Relay]
    Source: 'rime-earned/src/pieces/keygen.rs' -/
structure pieces.keygen.Relay where
  run : pieces.transcript.Transcript

/-- [rime_earned::pieces::keygen::Published]
    Source: 'rime-earned/src/pieces/keygen.rs' -/
structure pieces.keygen.Published where
  record : alloc.vec.Vec Std.U8
  first : Array Std.U8 64#usize
  signatures : alloc.vec.Vec Std.U8

end rime_earned
