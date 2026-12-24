-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.GlazeProof.Funs
import Rust.Glaze.Funs
import Rust.Pingo.Funs
import Rust.GlazeDealer.Funs
import Rust.PingoKeys.Funs
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::class::Class]
    Source: 'glaze/keygen/src/class.rs' -/
structure class.Class where
  list : glaze.list.List
  rows : alloc.vec.Vec glaze.params.Row
  sizes : alloc.vec.Vec Std.Usize
  levels : alloc.vec.Vec (Array Std.U64 2#usize)
  centre : Option (Array Std.U64 2#usize)

/-- [glaze_keygen::draws::Source]
    Source: 'glaze/keygen/src/draws.rs' -/
structure draws.Source where
  «class» : class.Class
  i : Std.Usize
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  shapes : alloc.vec.Vec gauss.Shape
  labels : Array pingo.stream.Label 2#usize

/-- [glaze_keygen::draws::Room]
    Source: 'glaze/keygen/src/draws.rs' -/
structure draws.Room where
  blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))
  input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize)

/-- Trait declaration: [glaze_keygen::Workers]
    Source: 'glaze/keygen/src/lib.rs' -/
structure Workers (Self : Type) where
  count : Self → Result Std.Usize

/-- [glaze_keygen::Alone]
    Source: 'glaze/keygen/src/lib.rs' -/
@[reducible]
def Alone := Unit

/-- [glaze_keygen::rests::Totals]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.Totals where
  carried : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))
  common : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))

/-- [glaze_keygen::rests::Plan]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.Plan where
  levels : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  factors : alloc.vec.Vec Std.U32
  parts : Std.Usize

/-- [glaze_keygen::rests::Worker]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.Worker where
  batch : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))
  scratch : draws.Room
  totals : rests.Totals

/-- [glaze_keygen::rests::Direct]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.Direct where
  sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))
  polys : Std.Usize
  totals : rests.Totals

/-- [glaze_keygen::rests::Asked]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.Asked where
  idle : alloc.vec.Vec Std.U32
  sized : alloc.vec.Vec Std.Usize
  tables : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))

/-- [glaze_keygen::rests::Memory]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.Memory where
  level : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))
  sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    16#usize)))

/-- [glaze_keygen::rests::Tables]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.Tables where
  n : Std.Usize
  lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  «at» : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  terms : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))

/-- [glaze_keygen::rests::All]
    Source: 'glaze/keygen/src/rests.rs' -/
structure rests.All where
  slices : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I32 16#usize))))
  totals : rests.Totals

/-- [glaze_keygen::store::Setup]
    Source: 'glaze/keygen/src/store.rs' -/
structure store.Setup where
  «class» : class.Class
  did : Array Std.U8 64#usize
  few : Std.Usize
  proof : glaze_proof.params.Params
  keys : alloc.vec.Vec Std.U8

/-- [glaze_keygen::run::KeyGen]
    Source: 'glaze/keygen/src/run.rs' -/
structure run.KeyGen where
  s : store.Setup
  i : Std.Usize
  round : Std.U8
  kem : zeroize.Zeroizing (Array Std.U8 64#usize)
  run : zeroize.Zeroizing (Array Std.U8 64#usize)
  signer : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize)
  held : alloc.vec.Vec (Std.U32 × Std.U8)
  seeds : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  sent : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
    Std.U8 32#usize)))
  roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))
  own : Array Std.U8 64#usize
  listed : alloc.vec.Vec Std.U8
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  expected : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  entries : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  opening : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  guard : zeroize.Zeroizing (Array Std.U8 32#usize)

/-- [glaze_keygen::run::Next]
    Source: 'glaze/keygen/src/run.rs' -/
@[discriminant isize]
inductive run.Next where
| Send : run.KeyGen → alloc.vec.Vec Std.U8 → run.Next
| Certify :
  alloc.vec.Vec Std.U8 →
  zeroize.Zeroizing (alloc.vec.Vec Std.U8) →
  alloc.vec.Vec Std.U8 →
  run.Next

/-- [glaze_keygen::run::Relay]
    Source: 'glaze/keygen/src/run.rs' -/
structure run.Relay where
  s : store.Setup
  seen : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  common : Array Std.Usize 5#usize
  parcels : alloc.vec.Vec (alloc.vec.Vec Std.Usize)

/-- [glaze_keygen::store::Record]
    Source: 'glaze/keygen/src/store.rs' -/
structure store.Record where
  s : store.Setup
  kid : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  centre : Option (alloc.vec.Vec (Array Std.I64 256#usize))
  t : alloc.vec.Vec (Array Std.U32 256#usize)

/-- [glaze_keygen::store::Store]
    Source: 'glaze/keygen/src/store.rs' -/
structure store.Store where
  record : store.Record
  i : Std.Usize
  kept : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [glaze_keygen::store::Keys]
    Source: 'glaze/keygen/src/store.rs' -/
@[reducible]
def _root_.glaze_keygen.store.Keys := alloc.vec.Vec glaze.session.Key

end glaze_keygen
