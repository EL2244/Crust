-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::error::Refusal]
    Source: 'moulin/majority-full/src/error.rs' -/
@[discriminant isize]
inductive error.Refusal where
| Form : error.Refusal
| OtherCommittee : error.Refusal
| NotApproved : error.Refusal
| NoKeyShare : error.Refusal
| Other : error.Refusal

/-- [moulin_majority_full::error::Error]
    Source: 'moulin/majority-full/src/error.rs' -/
@[discriminant isize]
inductive error.Error where
| TaskRefused : error.Refusal → error.Error
| OwnEntryChanged : error.Error
| BadEncoding : error.Error
| EchoFailed : error.Error
| NotASquare : error.Error
| BadKemInput : error.Error
| TooFewCandidates : error.Error
| KeyShareNameTaken : error.Error
| KeyShareNotStored : error.Error
| MarkNotStored : error.Error
| SigningRefused : error.Error
| CoinInconsistent : error.Error
| CoinRefused : error.Error
| RevealedValueFalse : error.Error
| SharesModQInconsistent : error.Error
| KeyRefused : error.Error
| DealtMisfit : error.Error
| OpenedMisfit : error.Error
| RowsDiffer : error.Error
| AuditFailed : error.Error
| EndRefused : error.Error
| StreamSpent : error.Error
| Disclosed : error.Error
| SourceFailed : error.Error
| BadMessage : error.Error
| NoSuchRun : error.Error
| Unapproved : error.Error
| BadCommittee : error.Error
| ReportsDisagree : error.Error
| BadKeyFile : error.Error
| CertificateFalse : error.Error
| NotMeant : error.Error
| WordDiffers : error.Error
| OtherKeyFile : error.Error
| KeyNotHeld : error.Error
| NoMark : error.Error
| ContextTooLong : error.Error
| BadBatch : error.Error
| BadResharing : error.Error

end moulin_majority_full
