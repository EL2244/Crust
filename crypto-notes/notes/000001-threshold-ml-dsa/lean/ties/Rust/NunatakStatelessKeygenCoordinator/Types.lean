-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.NunatakStateless.Funs
import Rust.NunatakStatelessKeygen.Funs
import Rust.NunatakStatelessKeygen.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::keygen::coordinator::Stamps]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Stamps where
  fresh : Array Std.U8 32#usize
  count : Std.U64
  awaited : Array (Option (Array Std.U8 64#usize)) 4#usize

/-- [nunatak_stateless::keygen::coordinator::Ending]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Ending where
  given : alloc.vec.Vec keygen.wire.Given
  wanted : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)
  due : Array Bool 4#usize
  held : Array Bool 4#usize
  short : Array (Array Bool 4#usize) 4#usize
  asked : Array Bool 4#usize
  tries : Array Std.Usize 4#usize
  repairing : Option Std.Usize
  forward_rounds : Std.Usize
  gave : Bool

/-- [nunatak_stateless::keygen::coordinator::Check]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Check where
  proofs : Array (Option (engine.Proof × (Array (Array Std.U8 32#usize)
    4#usize))) 4#usize
  sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize
  waits : Array (Array Bool 4#usize) 4#usize
  ends : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
    32#usize) 4#usize))) 4#usize
  again : Array (Array Bool 3#usize) 4#usize
  passed : Bool

/-- [nunatak_stateless::keygen::coordinator::Circuit]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Circuit where
  windows : Array (alloc.vec.Vec engine.Window) 2#usize
  points : Array (Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
    4#usize) 2#usize
  opened : Array (alloc.vec.Vec Std.U32) 2#usize
  stands : Array Bool 2#usize
  trusted : Bool
  bare : Bool
  check : keygen.coordinator.Check
  cubes : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
    32#usize) 4#usize))) 4#usize
  tees : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
    32#usize) 4#usize))) 4#usize
  on_line : Array (Array Bool 4#usize) 2#usize
  o3 : alloc.vec.Vec Std.U32
  tee : alloc.vec.Vec Std.U32
  finals : Array (Option (alloc.vec.Vec Std.U8)) 4#usize

/-- [nunatak_stateless::keygen::coordinator::Chosen]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Chosen where
  list : alloc.vec.Vec keygen.seeds.Header
  accepts : Array (Option (alloc.vec.Vec Std.U8)) 4#usize
  certificate : Option keygen.seeds.Certificate
  shown : Bool
  commits : Array (Option (alloc.vec.Vec Std.U8)) 4#usize
  bound : Bool
  endings : Array (Option ((Array Std.U8 64#usize) × (Array (Option
    (alloc.vec.Vec Std.U8)) 4#usize))) 4#usize
  ended : Bool
  refuted : Bool
  holders : Array Bool 4#usize
  missing : Array Bool 4#usize
  forwards : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize
  forwarded : Array (Array Bool 4#usize) 4#usize

/-- [nunatak_stateless::keygen::coordinator::Dealt]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Dealt where
  hellos : Array (Option keygen.seeds.Hello) 4#usize
  hello_due : Array Bool 4#usize
  version : Array Std.Usize 4#usize
  served : Array (Array Std.Usize 4#usize) 4#usize
  headers : Array (Option keygen.seeds.Header) 4#usize
  items : Array (Array (alloc.vec.Vec (keygen.seeds.Header ×
    keygen.seeds.Item)) 4#usize) 4#usize
  fresh : Array Bool 4#usize
  unseen : Array (Array Bool 4#usize) 4#usize
  «open» : Bool

/-- [nunatak_stateless::keygen::coordinator::Counts]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Counts where
  lists : Std.Usize
  repeats : Std.Usize
  complaints : Std.Usize

/-- [nunatak_stateless::keygen::coordinator::Ask]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[discriminant isize]
inductive keygen.coordinator.Ask where
| Marks : keygen.coordinator.Ask
| Hello : keygen.coordinator.Ask
| Deal : keygen.coordinator.Ask
| List : Bool → keygen.coordinator.Ask
| Forward : Std.Usize → keygen.coordinator.Ask
| Commit : Bool → keygen.coordinator.Ask
| Prove : keygen.coordinator.Ask
| Ends : keygen.coordinator.Ask
| Sign : keygen.coordinator.Ask
| Cubes : keygen.coordinator.Ask
| Key : keygen.coordinator.Ask
| Final : keygen.coordinator.Ask
| Tags : Std.Usize → Std.Usize → keygen.coordinator.Ask
| Repair : keygen.coordinator.Ask
| Pair : keygen.coordinator.Ask

/-- [nunatak_stateless::keygen::coordinator::Stage]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[discriminant isize]
inductive keygen.coordinator.Stage where
| Run : keygen.coordinator.Stage
| Deliver : keygen.coordinator.Stage
| Tags : keygen.coordinator.Stage
| RepairHello : keygen.coordinator.Stage
| RepairDeal : keygen.coordinator.Stage
| RepairForward : keygen.coordinator.Stage
| RepairOpen : keygen.coordinator.Stage
| RepairPair : keygen.coordinator.Stage
| Done : keygen.coordinator.Stage
| Failed : keygen.coordinator.Stage

/-- [nunatak_stateless::keygen::coordinator::Coordinator]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
structure keygen.coordinator.Coordinator where
  ids : Array (alloc.vec.Vec Std.U8) 4#usize
  pi : Array Std.U8 64#usize
  key : alloc.vec.Vec Std.U8
  secret : alloc.vec.Vec Std.U8
  coordinators : alloc.vec.Vec (Array Std.U8 64#usize)
  stage : keygen.coordinator.Stage
  paused : keygen.coordinator.Stage
  asked : Array (Option keygen.coordinator.Ask) 4#usize
  sent : Array (Array Std.U8 64#usize) 4#usize
  sent_whole : Array Bool 4#usize
  replies : Array (Option keygen.wire.Reply) 4#usize
  shown : alloc.vec.Vec keygen.seeds.Hello
  shown_version : Array Std.Usize 4#usize
  marks_due : Array Bool 4#usize
  took_over : Bool
  marks : Array (Option (Array Std.U8 64#usize)) 4#usize
  named : Array Bool 4#usize
  «open» : Array (Array Bool 16#usize) 4#usize
  whole : Array Bool 4#usize
  misses : Array Std.Usize 4#usize
  fails : Array (Array Std.Usize 16#usize) 4#usize
  level : Array Std.U8 4#usize
  best : Array Std.U8 4#usize
  moved : Bool
  idle : Bool
  lambda : Array Std.U8 64#usize
  dealt : keygen.coordinator.Dealt
  chosen : keygen.coordinator.Chosen
  circuit : keygen.coordinator.Circuit
  ending : keygen.coordinator.Ending
  rounds : Std.Usize
  refusals : alloc.vec.Vec (Std.Usize × Abort)
  stamps : keygen.coordinator.Stamps
  counts : keygen.coordinator.Counts

/-- [nunatak_stateless::keygen::coordinator::Status]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[discriminant isize]
inductive keygen.coordinator.Status where
| Going : keygen.coordinator.Status
| Deliver : keygen.coordinator.Status
| Done : keygen.coordinator.Status
| Failed : keygen.coordinator.Status

end nunatak_stateless
