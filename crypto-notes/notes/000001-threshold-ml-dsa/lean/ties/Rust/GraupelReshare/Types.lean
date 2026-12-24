-- Written by code/translate.sh from the crate graupel-reshare. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.GraupelFhe.Funs
import Rust.Graupel.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_reshare

/-- [graupel_reshare::Committee]
    Source: 'graupel/reshare/src/lib.rs' -/
structure Committee where
  threshold : Std.U8
  order : Std.U64
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [graupel_reshare::Task]
    Source: 'graupel/reshare/src/lib.rs' -/
structure Task where
  id : Array Std.U8 64#usize
  old : Committee
  new : Committee
  signers : alloc.vec.Vec Std.U8

/-- [graupel_reshare::Run]
    Source: 'graupel/reshare/src/lib.rs' -/
structure Run where
  task : Task
  place : Std.Usize
  numbers : alloc.vec.Vec Std.Usize
  lasting : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  fresh : zeroize.Zeroizing (Array Std.U8 48#usize)
  keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  id : Array Std.U8 64#usize

/-- [graupel_reshare::OldGreeted]
    Source: 'graupel/reshare/src/lib.rs' -/
structure OldGreeted where
  run : Run
  host : zeroize.Zeroizing (Array Std.U8 64#usize)
  share : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  sent : alloc.vec.Vec Std.U8
  secrets : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [graupel_reshare::OldJoined]
    Source: 'graupel/reshare/src/lib.rs' -/
structure OldJoined where
  run : Run
  share : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [graupel_reshare::NewGreeted]
    Source: 'graupel/reshare/src/lib.rs' -/
structure NewGreeted where
  run : Run
  host : zeroize.Zeroizing (Array Std.U8 64#usize)
  group : graupel.key.GroupKey
  sent : alloc.vec.Vec Std.U8
  secrets : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [graupel_reshare::NewJoined]
    Source: 'graupel/reshare/src/lib.rs' -/
structure NewJoined where
  run : Run
  group : graupel.key.GroupKey

/-- [graupel_reshare::NewAdded]
    Source: 'graupel/reshare/src/lib.rs' -/
structure NewAdded where
  run : Run
  group : graupel.key.GroupKey
  point : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [graupel_reshare::NewWeighed]
    Source: 'graupel/reshare/src/lib.rs' -/
structure NewWeighed where
  run : Run
  group : graupel.key.GroupKey
  point : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  view : Array Std.U8 64#usize
  weights : alloc.vec.Vec Std.I8

/-- [graupel_reshare::NewListed]
    Source: 'graupel/reshare/src/lib.rs' -/
structure NewListed where
  run : Run
  group : graupel.key.GroupKey
  share : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  view : Array Std.U8 64#usize
  list : alloc.vec.Vec Std.U8

/-- [graupel_reshare::NewStored]
    Source: 'graupel/reshare/src/lib.rs' -/
structure NewStored where
  handle : Array Std.U8 64#usize
  party : Std.U8
  sent : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  expected : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [graupel_reshare::Coordinator]
    Source: 'graupel/reshare/src/lib.rs' -/
structure Coordinator where
  task : Array Std.U8 64#usize
  id : Array Std.U8 64#usize
  view : Array Std.U8 64#usize
  signers : alloc.vec.Vec Std.U8
  old : Std.Usize
  new : Std.Usize
  threshold : Std.Usize
  group : graupel.key.GroupKey
  keyed : alloc.vec.Vec (alloc.vec.Vec Std.Usize)

end graupel_reshare
