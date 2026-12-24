import MoulinHelped.Proof.AlgShift
import MoulinHelped.Proof.Findings.AuditRunEnd
import MoulinHelped.Proof.Findings.DrawsHand
import MoulinHelped.Proof.Findings.FamilyJoin
import MoulinHelped.Proof.Findings.MidHit
import MoulinHelped.Proof.Findings.Union
import MoulinHelped.Proof.Packed.AlgAll
import MoulinHelped.Proof.Packed.FindRare
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped
open Classical

theorem Find.finds_of_parts (ends : MoulinHelped.Ends) (planned : Planned) (hit : Find.EarlyHit) (audit : Find.EarlyAudit) : FailureGivesFinding :=
  Find.finds_of ends planned (Find.findBatch_of hit audit)

/-- Each failure gives a finding, from the parts on early hits and early audits. -/
theorem finds (ends : Ends) (keeps : Keeps) (planned : Planned) : FailureGivesFinding :=
  Find.finds_of_parts ends planned
    (Find.earlyHit_of keeps planned Find.midTied (Find.hitFixed_of Find.hitRid)
      (Find.fixedRare_of (Find.shiftBound_of keeps planned) planned shifts (Packed.shifts sizes)) (Find.quietHit planned))
    (Find.earlyAudit_of keeps planned)

end MoulinHelped
