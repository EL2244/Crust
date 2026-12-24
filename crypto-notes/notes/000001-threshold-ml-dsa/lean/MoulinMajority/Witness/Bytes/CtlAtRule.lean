import MoulinMajority.Witness.Bytes.CtlAtOn
import MoulinMajority.Witness.Bytes.CtlAtRun
import MoulinMajority.Witness.Bytes.CtlCopy
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (Tri kit)

theorem ca_rule_drawless (pk : Party Tri → Bytes) : Drawless (caRule pk) := by
  simp [caRule, Drawless]

theorem ca_control_rule : ControlAt false true := by
  obtain ⟨o, ho, y, hy, hm⟩ := ca_rule_off
  obtain ⟨o', ho', y', hy', hm'⟩ := ca_rule_on
  refine ⟨Tri, kit, 1, caRule, fun _ => [], caResp, o, o', y, y', ByteMove.Run.tri_ok, ByteMove.Run.kit_ok',
    ca_rule_drawless, ca_ends, ho, hy, hm, ?_, hy', hm'⟩
  show Answered caResp (meet kit (caRule fun _ => []) (coordinator 1) {}) [] o'
  rw [← copies Tri kit]
  exact ho'
end MoulinMajority.OnBytes.Witness
