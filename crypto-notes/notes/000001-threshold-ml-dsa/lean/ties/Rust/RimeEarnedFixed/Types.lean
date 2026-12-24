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

/-- [rime_earned::fixed_set::check::Sampled]
    Source: 'rime-earned/src/fixed_set/check.rs' -/
structure fixed_set.check.Sampled where
  row : params.Row
  key : capped.wipe.Wiped (Array Std.U8 32#usize)
  label : Array Std.U8 64#usize
  gram : capped.wipe.Wiped (alloc.vec.Vec Std.I64)
  two : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize))

/-- [rime_earned::fixed_set::check::Tally]
    Source: 'rime-earned/src/fixed_set/check.rs' -/
structure fixed_set.check.Tally where
  label : Array Std.U8 64#usize
  «from» : Std.U64
  «to» : Std.U64
  hits : capped.wipe.Wiped (alloc.vec.Vec Std.U64)

/-- [rime_earned::fixed_set::describe::Description]
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
structure fixed_set.describe.Description where
  bytes : alloc.vec.Vec Std.U8
  row : params.Row
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  pid : Array Std.U8 64#usize

/-- [rime_earned::fixed_set::transcript::Listed]
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
structure fixed_set.transcript.Listed where
  entry : alloc.vec.Vec Std.U8
  sig : alloc.vec.Vec Std.U8

/-- [rime_earned::fixed_set::transcript::Transcript]
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
structure fixed_set.transcript.Transcript where
  d : fixed_set.describe.Description
  round : Std.U16
  views : alloc.vec.Vec (Array Std.U8 64#usize)
  entries : alloc.vec.Vec (alloc.vec.Vec fixed_set.transcript.Listed)
  rho : Array Std.U8 32#usize
  sid : Array Std.U8 64#usize
  «public» : alloc.vec.Vec Std.U8

/-- [rime_earned::fixed_set::keygen::KeyGen]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
structure fixed_set.keygen.KeyGen where
  run : fixed_set.transcript.Transcript
  seed : capped.wipe.Wiped (Array Std.U8 32#usize)
  i : Std.U16
  root : capped.wipe.Wiped (Array Std.U8 64#usize)
  role : capped.wipe.Wiped (Array Std.U8 64#usize)
  dz : capped.wipe.Wiped (Array Std.U8 64#usize)
  lower : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  upper : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  kept : Std.U8
  mine : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  first : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  guard : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::fixed_set::keygen::Certified]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
structure fixed_set.keygen.Certified where
  mark : Array Std.U8 64#usize
  message : capped.wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_earned::fixed_set::keygen::Pending]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
structure fixed_set.keygen.Pending where
  mark : Array Std.U8 64#usize
  run : fixed_set.keygen.KeyGen

/-- [rime_earned::fixed_set::keygen::Search]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
structure fixed_set.keygen.Search where
  run : fixed_set.keygen.KeyGen
  r : Std.U8
  x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  label : Array Std.U8 64#usize
  sampled : fixed_set.check.Sampled
  tables : capped.spectrum.Tables

/-- [rime_earned::fixed_set::keygen::Next]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[discriminant isize]
inductive fixed_set.keygen.Next where
| Round : fixed_set.keygen.Pending → fixed_set.keygen.Next
| Check : fixed_set.keygen.Search → fixed_set.keygen.Next
| Certified : fixed_set.keygen.Certified → fixed_set.keygen.Next

/-- [rime_earned::fixed_set::keygen::Parcel]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
structure fixed_set.keygen.Parcel where
  mac : Array Std.U8 64#usize
  ct : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  key : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::fixed_set::keygen::Try]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
structure fixed_set.keygen.Try where
  found : Option (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  ended : Bool

/-- [rime_earned::fixed_set::record::Made]
    Source: 'rime-earned/src/fixed_set/record.rs' -/
structure fixed_set.record.Made where
  g : group.Group
  sid : Array Std.U8 64#usize
  ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [rime_earned::fixed_set::keygen::Relay]
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
structure fixed_set.keygen.Relay where
  run : fixed_set.transcript.Transcript

/-- [rime_earned::fixed_set::record::Checked]
    Source: 'rime-earned/src/fixed_set/record.rs' -/
structure fixed_set.record.Checked where
  made : fixed_set.record.Made
  description : fixed_set.describe.Description
  boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)

end rime_earned
