import MoulinMajority.Proof.AlgShift
import MoulinMajority.Proof.Findings.AuditRunEnd
import MoulinMajority.Proof.Findings.DrawsHand
import MoulinMajority.Proof.Findings.FamilyJoin
import MoulinMajority.Proof.Findings.MidHit
import MoulinMajority.Proof.Findings.Union
import MoulinMajority.Proof.Packed.AlgAll
import MoulinMajority.Proof.Packed.FindRare
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority
open Classical

theorem Find.finds_of_parts (ends : MoulinMajority.Ends) (planned : Planned) (hit : Find.EarlyHit) (audit : Find.EarlyAudit) : FailureGivesFinding :=
  Find.finds_of ends planned (Find.findBatch_of hit audit)

/-- Each failure gives a finding, from the parts on early hits and early audits. -/
theorem finds (ends : Ends) (keeps : Keeps) (planned : Planned) : FailureGivesFinding :=
  Find.finds_of_parts ends planned
    (Find.earlyHit_of keeps planned Find.midTied (Find.hitFixed_of Find.hitRid)
      (Find.fixedRare_of (Find.shiftBound_of keeps planned) planned shifts (Packed.shifts sizes)) (Find.quietHit planned))
    (Find.earlyAudit_of keeps planned)

end MoulinMajority
