import LateApproval.Proof.Two.Join
import LateApproval.Proof.Two.Ruled
import LateApproval.Proof.Two.Track
import LateApproval.Proof.Two.Same
import LateApproval.Proof.Two.Counts
import MoulinTables.Proof.Two.Errors
import MoulinTables.Proof.Two.Verdict
import MoulinTables.Proof.Coin.Tail

/-! # The bound for released messages in two rounds, from the steps for any form -/
namespace LateApproval.Two
open MoulinTables

theorem core_of (core : StepCore) (signer : StepSigner) : Core :=
  core_of_steps core signer stepRules stepTrack stepAlike stepFits (Two.formOk Two.knownErrors (Two.verdict coinTail))

end LateApproval.Two
