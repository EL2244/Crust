-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.NunatakStateless.Funs
import Rust.MldsaListed.Funs
import Rust.NunatakStatelessKeygen.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::bytes::Code]
    Source: 'nunatak-stateless/src/bytes.rs' -/
structure bytes.Code where
  bytes : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::bytes::Reader]
    Source: 'nunatak-stateless/src/bytes.rs' -/
structure bytes.Reader where
  bytes : Slice Std.U8
  «at» : Std.Usize

/-- [nunatak_stateless::engine::Window]
    Source: 'nunatak-stateless/src/engine.rs' -/
structure engine.Window where
  segment : Std.Usize
  lo : Std.Usize
  hi : Std.Usize
  parties : Array Std.Usize 3#usize

/-- [nunatak_stateless::engine::Product]
    Source: 'nunatak-stateless/src/engine.rs' -/
structure engine.Product where
  x : alloc.vec.Vec Std.U32
  y : alloc.vec.Vec Std.U32
  mask : alloc.vec.Vec Std.U32
  zero : alloc.vec.Vec Std.U32

/-- [nunatak_stateless::extension::Fq16]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16 := Array Std.U32 16#usize

/-- [nunatak_stateless::engine::Proof]
    Source: 'nunatak-stateless/src/engine.rs' -/
structure engine.Proof where
  nu : extension.Fq16
  rounds : alloc.vec.Vec extension.Fq16

/-- [nunatak_stateless::engine::Claims]
    Source: 'nunatak-stateless/src/engine.rs' -/
structure engine.Claims where
  x : alloc.vec.Vec extension.Fq16
  y : alloc.vec.Vec extension.Fq16
  linear : extension.Fq16

/-- [nunatak_stateless::keygen::seeds::Bytes]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Bytes where
  b : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize
  held : Array (Array Bool 4#usize) 4#usize

/-- [nunatak_stateless::keygen::seeds::Header]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Header where
  «from» : Std.Usize
  draw : Std.U8
  table : Array (Array Std.U8 64#usize) 4#usize
  hashes : alloc.vec.Vec (Array Std.U8 64#usize)
  sig : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::keygen::seeds::Certificate]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Certificate where
  accepts : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))
  key : alloc.vec.Vec Std.U8
  sig : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::keygen::disk::Marked]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
structure keygen.disk.Marked where
  list : alloc.vec.Vec keygen.seeds.Header
  bytes : keygen.seeds.Bytes
  certificate : keygen.seeds.Certificate

/-- [nunatak_stateless::keygen::disk::Committed]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
structure keygen.disk.Committed where
  list : alloc.vec.Vec keygen.seeds.Header
  bytes : keygen.seeds.Bytes
  commits : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))

/-- [nunatak_stateless::keygen::disk::Last]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
structure keygen.disk.Last where
  replies : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  finals : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))
  tags : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize
  sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize
  finished : Bool

/-- [nunatak_stateless::keygen::seeds::Part]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Part where
  draw : Std.U8
  p : Array Std.U8 32#usize

/-- [nunatak_stateless::keygen::disk::Disk]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
structure keygen.disk.Disk where
  rules : Std.U32
  purpose : Array Std.U8 64#usize
  me : Std.Usize
  draw : Std.U8
  lost : Bool
  sigma : Array Std.U8 64#usize
  named : alloc.vec.Vec (Array Std.U8 64#usize)
  parts : Array (Option keygen.seeds.Part) 4#usize
  marked : Option keygen.disk.Marked
  committed : Option keygen.disk.Committed
  last : Option keygen.disk.Last

/-- [nunatak_stateless::keygen::key::Factors]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
structure keygen.key.Factors where
  places : alloc.vec.Vec Std.Usize
  alpha : alloc.vec.Vec Std.U32
  beta : alloc.vec.Vec Std.U32

/-- [nunatak_stateless::keygen::key::Opening]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
structure keygen.key.Opening where
  me : Std.Usize
  pair : Array (Option (Array Std.U8 32#usize)) 4#usize
  kd0 : Array Std.U8 64#usize
  step : Std.U8
  view : Array Std.U8 64#usize

/-- [nunatak_stateless::keygen::wire::Given]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
structure keygen.wire.Given where
  «from» : Std.Usize
  «to» : Std.Usize
  about : Std.Usize
  full : Bool
  body : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::keygen::published::Published]
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
structure keygen.published.Published where
  kd : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  t : alloc.vec.Vec Std.U32
  finals : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))

/-- [nunatak_stateless::keygen::seeds::Purpose]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Purpose where
  task : alloc.vec.Vec Std.U8
  identities : Array (alloc.vec.Vec Std.U8) 4#usize
  rules : Std.U32

/-- [nunatak_stateless::keygen::seeds::Hello]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Hello where
  «from» : Std.Usize
  draw : Std.U8
  keys : Array (alloc.vec.Vec Std.U8) 4#usize
  sig : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::keygen::seeds::Item]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Item where
  «to» : Std.Usize
  key_hash : Array Std.U8 64#usize
  ct : alloc.vec.Vec Std.U8
  masked : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::keygen::seeds::Route]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Route where
  purpose : Array Std.U8 64#usize
  «from» : Std.Usize
  «to» : Std.Usize

/-- [nunatak_stateless::keygen::seeds::Dealing]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Dealing where
  header : keygen.seeds.Header
  items : alloc.vec.Vec keygen.seeds.Item

/-- [nunatak_stateless::keygen::seeds::Complaint]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Complaint where
  «by» : Std.Usize
  accused : Std.Usize
  header : Option keygen.seeds.Header
  forward : Option (alloc.vec.Vec Std.U8)
  item : keygen.seeds.Item
  seed : Array Std.U8 64#usize

/-- [nunatak_stateless::keygen::seeds::Opened]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[discriminant isize]
inductive keygen.seeds.Opened where
| Ignored : keygen.seeds.Opened
| Good : alloc.vec.Vec Std.U8 → keygen.seeds.Opened
| False : keygen.seeds.Opened

/-- [nunatak_stateless::keygen::seeds::Forward]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Forward where
  «from» : Std.Usize
  list : Array Std.U8 64#usize
  item : keygen.seeds.Item
  sig : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::keygen::seeds::Held]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Held where
  list : Array Std.U8 64#usize
  bytes : keygen.seeds.Bytes
  parts : Array (Option keygen.seeds.Part) 4#usize

/-- [nunatak_stateless::keygen::seeds::Gathered]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Gathered where
  held : keygen.seeds.Held
  complaint : Option keygen.seeds.Complaint
  missing : alloc.vec.Vec (Std.Usize × Std.Usize)

/-- [nunatak_stateless::keygen::seeds::Own]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
structure keygen.seeds.Own where
  me : Std.Usize
  draw : Std.U8
  sigma : Array Std.U8 64#usize
  purpose : Array Std.U8 64#usize
  ids : Array (alloc.vec.Vec Std.U8) 4#usize

/-- [nunatak_stateless::keygen::wire::Request]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[discriminant isize]
inductive keygen.wire.Request where
| Start : keygen.wire.Request
| Hellos : alloc.vec.Vec keygen.seeds.Hello → keygen.wire.Request
| List :
  alloc.vec.Vec keygen.seeds.Header →
  alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item) →
  alloc.vec.Vec keygen.seeds.Forward →
  alloc.vec.Vec engine.Window →
  keygen.wire.Request
| Forward :
  alloc.vec.Vec keygen.seeds.Header →
  keygen.seeds.Hello →
  keygen.wire.Request
| Commit :
  Option keygen.seeds.Certificate →
  alloc.vec.Vec Std.U32 →
  alloc.vec.Vec engine.Window →
  keygen.wire.Request
| Prove :
  alloc.vec.Vec Std.U32 →
  alloc.vec.Vec engine.Window →
  keygen.wire.Request
| Ends :
  alloc.vec.Vec (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
    (alloc.vec.Vec Std.U8))) →
  keygen.wire.Request
| SignProof : keygen.wire.Request
| Cubes :
  alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)) →
  alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))
    →
  keygen.wire.Request
| Key :
  (Std.Usize × (alloc.vec.Vec Std.U32)) →
  Array (Array Std.U8 32#usize) 4#usize →
  keygen.wire.Request
| Final :
  (Std.Usize × (alloc.vec.Vec Std.U32)) →
  Array (Array Std.U8 32#usize) 4#usize →
  keygen.wire.Request
| Tags : Std.Usize → Std.Usize → keygen.wire.Request
| Repair :
  alloc.vec.Vec keygen.seeds.Header →
  alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item) →
  alloc.vec.Vec keygen.seeds.Forward →
  alloc.vec.Vec (alloc.vec.Vec Std.U32) →
  alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)) →
  alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)) →
  keygen.wire.Request
| PairWith : keygen.seeds.Header → keygen.seeds.Item → keygen.wire.Request
| Marks : keygen.wire.Request
| At : Array Std.U8 64#usize → keygen.wire.Request → keygen.wire.Request
| Whole : alloc.vec.Vec keygen.wire.Request → keygen.wire.Request

/-- [nunatak_stateless::keygen::wire::Reply]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[discriminant isize]
inductive keygen.wire.Reply where
| Hello : keygen.seeds.Hello → keygen.wire.Reply
| Deal : keygen.seeds.Dealing → keygen.wire.Reply
| Accept :
  alloc.vec.Vec Std.U8 →
  alloc.vec.Vec (alloc.vec.Vec Std.U32) →
  keygen.wire.Reply
| Complaint : keygen.seeds.Complaint → keygen.wire.Reply
| Missing : alloc.vec.Vec (Std.Usize × Std.Usize) → keygen.wire.Reply
| Forward : keygen.seeds.Forward → keygen.wire.Reply
| Commit :
  Option (alloc.vec.Vec Std.U8) →
  alloc.vec.Vec (alloc.vec.Vec Std.U32) →
  keygen.wire.Reply
| Proof :
  engine.Proof →
  Array (Array Std.U8 32#usize) 4#usize →
  keygen.wire.Reply
| Complain : alloc.vec.Vec Std.Usize → keygen.wire.Reply
| ProofSig : alloc.vec.Vec Std.U8 → keygen.wire.Reply
| Ends :
  alloc.vec.Vec Std.U32 →
  Array (Array Std.U8 32#usize) 4#usize →
  keygen.wire.Reply
| Vector :
  alloc.vec.Vec Std.U32 →
  Array (Array Std.U8 32#usize) 4#usize →
  keygen.wire.Reply
| Final :
  alloc.vec.Vec Std.U8 →
  alloc.vec.Vec keygen.wire.Given →
  keygen.wire.Reply
| Given : keygen.wire.Given → keygen.wire.Reply
| Marks :
  Option ((alloc.vec.Vec keygen.seeds.Header) × keygen.seeds.Certificate) →
  Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8)))) →
  Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))) →
  keygen.wire.Reply

/-- [nunatak_stateless::keygen::wire::Delivery]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
structure keygen.wire.Delivery where
  finals : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))
  given : alloc.vec.Vec keygen.wire.Given
  last : Bool

/-- [nunatak_stateless::keygen::Run]
    Source: 'nunatak-stateless/src/keygen.rs' -/
structure keygen.Run where
  list : alloc.vec.Vec keygen.seeds.Header
  lambda : Array Std.U8 64#usize
  held : keygen.seeds.Held
  kd0 : Array Std.U8 64#usize
  seeds : Array (Array Std.U8 32#usize) 4#usize
  pair : Array (Option (Array Std.U8 32#usize)) 4#usize
  v0 : Array Std.U8 64#usize
  products : alloc.vec.Vec engine.Product
  o1 : alloc.vec.Vec Std.U32
  v1 : Array Std.U8 64#usize
  o2 : alloc.vec.Vec Std.U32
  v2 : Array Std.U8 64#usize
  windows : alloc.vec.Vec engine.Window
  ctx : Array Std.U8 64#usize
  gamma : extension.Fq16
  proof : Option engine.Proof
  provers : alloc.vec.Vec Std.Usize
  proofs : alloc.vec.Vec engine.Proof
  ends : alloc.vec.Vec Std.U32
  vector : alloc.vec.Vec Std.U32
  o3 : alloc.vec.Vec Std.U32
  v3 : Array Std.U8 64#usize
  factors : Option keygen.key.Factors
  rho : Array Std.U8 32#usize
  t_vector : alloc.vec.Vec Std.U32

/-- [nunatak_stateless::keygen::Done]
    Source: 'nunatak-stateless/src/keygen.rs' -/
structure keygen.Done where
  kd : Array Std.U8 64#usize
  kd0 : Array Std.U8 64#usize
  body : alloc.vec.Vec Std.U8
  pk : alloc.vec.Vec Std.U8
  t0 : alloc.vec.Vec Std.I32
  pieces : Array (alloc.vec.Vec Std.U32) 4#usize
  seeds : Array (Array Std.U8 32#usize) 4#usize
  pair : Array (Option (Array Std.U8 32#usize)) 4#usize
  names : Array (Array Std.U8 64#usize) 4#usize
  cookie : Array Std.U8 32#usize

/-- [nunatak_stateless::keygen::Party]
    Source: 'nunatak-stateless/src/keygen.rs' -/
structure keygen.Party where
  me : Std.Usize
  ids : Array (alloc.vec.Vec Std.U8) 4#usize
  purpose : Array Std.U8 64#usize
  sk : alloc.vec.Vec Std.U8
  disk : keygen.disk.Disk
  served : Array (alloc.vec.Vec (Array Std.U8 64#usize)) 4#usize
  run : Option keygen.Run
  done : Option keygen.Done

end nunatak_stateless
