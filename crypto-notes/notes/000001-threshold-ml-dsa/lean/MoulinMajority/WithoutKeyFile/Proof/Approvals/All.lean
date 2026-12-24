import MoulinMajority.Proof.All
import MoulinMajority.Proof.LinkAll
import MoulinMajority.WithoutKeyFile.Proof.Approvals.CoreAll
import MoulinMajority.WithoutKeyFile.Proof.Approvals.GateEnds
import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinAll
import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinSmall
import MoulinMajority.WithoutKeyFile.Proof.Approvals.WireAll
namespace MoulinMajority.WithoutKeyFile.Approvals
theorem security : Claims :=
  have W := wired cored
  have J := joined linked MoulinMajority.security.2.2.1
  ⟨fun G k ok => (J G k _ _ _ ok small_unit).1 (filed_ends W ok),
    fun G k a ok => (J G k _ _ _ ok small_forged).2 (approved_ends W ok) a,
    fun G k ok => (J G k _ _ _ ok small_unit).1 (granted_ends W ok),
    fun G k a ok => (J G k _ _ _ ok small_cert).2 (certified_ends W ok) a,
    fun G k a ok => (J G k _ _ _ ok small_trust).2 (trusted_ends W ok) a⟩
end MoulinMajority.WithoutKeyFile.Approvals
