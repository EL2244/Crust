-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Participant
import Rust.MoulinMajorityFull.Types.SignerValues
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signer::party::Run]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Run := Std.U64 × participant.Run

/-- [moulin_majority_full::signer::party::Batch]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Batch := signer.party.Run

/-- [moulin_majority_full::signer::party::Next]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[discriminant isize]
inductive signer.party.Next where
| Send : alloc.vec.Vec Std.U8 → signer.party.Next
| Report : signer.values.Report → signer.party.Next
| Ready : signer.party.Batch → signer.party.Next
| Last : alloc.vec.Vec Std.U8 → signer.party.Next
| Missed : signer.party.Next
| Complaint : alloc.vec.Vec Std.U8 → signer.party.Next
| Reshared : alloc.vec.Vec Std.U8 → signer.party.Next

/-- [moulin_majority_full::signer::party::Signer]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
structure signer.party.Signer where
  participant : moulin_majority_full.participant.Participant
  number : Std.U64
  committee : Array Std.U8 64#usize
  title : signer.values.Title
  key_generations : Std.U64
  messages : alloc.collections.btree.map.BTreeMap (Array Std.U8 64#usize)
    ((Array Std.U8 64#usize) × (Option signer.values.Holding)) Global

end moulin_majority_full
