import LateApproval.Proof.Core
import LateApproval.Proof.Clip
import LateApproval.Proof.Back
import LateApproval.Proof.Hide
import LateApproval.Proof.Ahead
import LateApproval.Proof.Spare
import LateApproval.Proof.Arm
import LateApproval.Proof.Signer
import MoulinTables.Proof.Whole
import MoulinTables.Proof.TableBounds
import MoulinTables.Proof.Shifts

/-! # The steps for any form, joined -/
namespace LateApproval
open MoulinTables

theorem stepCore : StepCore :=
  core_of stepEarly stepSmall (stepTilt (oneTest tableBounds) shifts) stepClip stepBack stepHide stepAhead stepSpare stepArm

end LateApproval
