-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Error
import Rust.MoulinMajorityFull.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::error::{impl core::convert::From<moulin_majority_full::End> for moulin_majority_full::error::Error}::from]:
    Source: 'moulin/majority-full/src/error.rs' -/
def _root_.moulin_majority_full.error.Error.Insts.CoreConvertFromEnd.from
  («end» : End) : Result error.Error := do
  match «end» with
  | End.Failed t =>
    match t with
    | Test.TaskForm => ok (error.Error.TaskRefused error.Refusal.Other)
    | Test.OwnEntry => ok error.Error.OwnEntryChanged
    | Test.Encoding => ok error.Error.BadEncoding
    | Test.EchoTag => ok error.Error.EchoFailed
    | Test.SquareOrBit => ok error.Error.NotASquare
    | Test.KemInput => ok error.Error.BadKemInput
    | Test.FreeName => ok error.Error.KeyShareNameTaken
    | Test.FreshAttempts => ok error.Error.SigningRefused
    | Test.CoinDegree => ok error.Error.CoinInconsistent
    | Test.CoinRange => ok error.Error.CoinRefused
    | Test.Products => ok error.Error.RevealedValueFalse
    | Test.SharesModQ => ok error.Error.SharesModQInconsistent
    | Test.KeySize => ok error.Error.KeyRefused
    | Test.DealtDegree => ok error.Error.DealtMisfit
    | Test.OpenedDegree => ok error.Error.OpenedMisfit
    | Test.ResharedRows => ok error.Error.RowsDiffer
    | Test.AuditedRounding => ok error.Error.AuditFailed
    | Test.EndAllowed => ok error.Error.EndRefused
    | Test.StreamLeft => ok error.Error.StreamSpent
  | End.FewCandidates => ok error.Error.TooFewCandidates
  | End.Disk => ok error.Error.KeyShareNotStored
  | End.Source => ok error.Error.SourceFailed
  | End.BadMessage => ok error.Error.BadMessage
  | End.NoRun => ok error.Error.NoSuchRun
  | End.Disclosed => ok error.Error.Disclosed

/-- Trait implementation: [moulin_majority_full::error::{impl core::convert::From<moulin_majority_full::End> for moulin_majority_full::error::Error}]
    Source: 'moulin/majority-full/src/error.rs' -/
@[reducible]
def _root_.moulin_majority_full.error.Error.Insts.CoreConvertFromEnd : core.convert.From error.Error End
  := {
  «from» := error.Error.Insts.CoreConvertFromEnd.from
}

end moulin_majority_full
