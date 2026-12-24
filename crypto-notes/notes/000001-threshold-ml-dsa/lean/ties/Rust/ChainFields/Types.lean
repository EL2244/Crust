-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Seed.Funs
import Rust.VarveKeys.Funs
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_fields

/-- [chain_prepared::votes::Certificate]
    Source: 'prepared/src/votes.rs' -/
structure votes.Certificate where
  seed : Option (Array Std.U8 32#usize)
  tail : bytes.bytes.Bytes
  voters : Array Std.U8 16#usize
  fields : bytes.bytes.Bytes

/-- [chain_prepared::votes::Prepared]
    Source: 'prepared/src/votes.rs' -/
structure votes.Prepared where
  setup : alloc.sync.Arc varve.setup.Setup
  table : varve.table.Table

/-- [chain_prepared::votes::Reads]
    Source: 'prepared/src/votes.rs' -/
@[discriminant isize]
inductive votes.Reads where
| Nothing : votes.Reads
| Table :
  alloc.sync.Arc votes.Prepared →
  alloc.sync.Arc varve.table.HashedHead →
  votes.Reads
| Unchecked : votes.Reads

/-- [chain_prepared::votes::Refusal]
    Source: 'prepared/src/votes.rs' -/
@[discriminant isize]
inductive votes.Refusal where
| Malformed : Std.U32 → votes.Refusal
| Unknown : Std.U32 → votes.Refusal
| Twice : Std.U32 → votes.Refusal
| Few : Std.U32 → Std.U32 → votes.Refusal
| Failed : votes.Refusal

/-- [chain_prepared::votes::Side]
    Source: 'prepared/src/votes.rs' -/
structure votes.Side where
  epoch : Std.U64
  members : Std.Usize
  reads : votes.Reads

/-- [chain_prepared::votes::Record]
    Source: 'prepared/src/votes.rs' -/
structure votes.Record where
  held : alloc.collections.btree.map.BTreeMap (Std.U64 × Std.U64) ((Array
    Std.U8 32#usize) × bytes.bytes.Bytes) Global
  floor : (Std.U64 × Std.U64)
  tested : (Std.U64 × Std.U64)
  built : (Std.U64 × Std.U64)

end chain_fields
