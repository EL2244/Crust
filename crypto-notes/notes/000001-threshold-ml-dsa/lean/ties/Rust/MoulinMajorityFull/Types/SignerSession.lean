-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Coordinator
import Rust.MoulinMajorityFull.Types.CoreSrcMarker
import Rust.MoulinMajorityFull.Types.Error
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signer::session::Party]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[discriminant isize]
inductive signer.session.Party where
| Old : Std.U8 → signer.session.Party
| New : Std.U8 → signer.session.Party

/-- [moulin_majority_full::signer::session::Session]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
structure signer.session.Session (Out : Type) where
  coordinator : Option moulin_majority_full.coordinator.Coordinator
  places : alloc.vec.Vec signer.session.Party
  out : core.marker.PhantomData Out

/-- Trait declaration: [moulin_majority_full::signer::session::Outcome]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
structure signer.session.Outcome (Self : Type) where
  of : coordinator.Turn → Option coordinator.Coordinator → Slice
    signer.session.Party → Result ((core.result.Result Self error.Error) ×
    (Option coordinator.Coordinator))

/-- [moulin_majority_full::signer::session::ReadyBatch]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
structure signer.session.ReadyBatch where
  coordinator : moulin_majority_full.coordinator.Coordinator
  parties : alloc.vec.Vec Std.U8

end moulin_majority_full
