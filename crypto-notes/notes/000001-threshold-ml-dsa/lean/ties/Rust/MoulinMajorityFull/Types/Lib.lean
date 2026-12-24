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

/-- [moulin_majority_full::Test]
    Source: 'moulin/majority-full/src/lib.rs' -/
@[discriminant isize]
inductive Test where
| TaskForm : Test
| OwnEntry : Test
| Encoding : Test
| EchoTag : Test
| SquareOrBit : Test
| KemInput : Test
| FreeName : Test
| FreshAttempts : Test
| CoinDegree : Test
| CoinRange : Test
| Products : Test
| SharesModQ : Test
| KeySize : Test
| DealtDegree : Test
| OpenedDegree : Test
| ResharedRows : Test
| AuditedRounding : Test
| EndAllowed : Test
| StreamLeft : Test

/-- [moulin_majority_full::End]
    Source: 'moulin/majority-full/src/lib.rs' -/
@[discriminant isize]
inductive End where
| Failed : Test → End
| FewCandidates : End
| Disk : End
| Source : End
| BadMessage : End
| NoRun : End
| Disclosed : End

end moulin_majority_full
