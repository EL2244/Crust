-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Identify
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait declaration: [moulin_majority_full::open::Opens]
    Source: 'moulin/majority-full/src/open.rs' -/
structure open.Opens (Self : Type) where
  fieldScalarInst : field.Scalar Self
  column : alloc.vec.Vec Self → Result identify.Column

/-- Trait declaration: [moulin_majority_full::open::Opener]
    Source: 'moulin/majority-full/src/open.rs' -/
structure open.Opener (Self : Type) where
  prepRunningInst : prep.Running Self
  spread_rows : forall {F : Type} (fieldScalarInst : field.Scalar F), Self →
    link.received.Received → Std.Usize → Slice F → Result (secret.Secret
    (alloc.vec.Vec F))
  misfits : forall {F : Type} (OpensInst : open.Opens F), Self → Slice F →
    Std.Usize → Result Self
  meet : forall {F : Type} (fieldScalarInst : field.Scalar F), Self → Slice F →
    Slice F → Result ((core.result.Result Unit End) × Self)

/-- [moulin_majority_full::open::Symbols]
    Source: 'moulin/majority-full/src/open.rs' -/
structure open.Symbols (F : Type) where
  values : secret.Secret (alloc.vec.Vec F)
  count : Std.Usize

end moulin_majority_full
