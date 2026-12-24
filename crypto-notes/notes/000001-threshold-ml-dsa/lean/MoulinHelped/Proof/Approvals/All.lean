import MoulinHelped.Proof.All
import MoulinHelped.Proof.Approvals.CoreAll
import MoulinHelped.Proof.Approvals.GateEnds
import MoulinHelped.Proof.Approvals.JoinAll
import MoulinHelped.Proof.Approvals.JoinSmall
import MoulinHelped.Proof.Approvals.WireAll
import MoulinHelped.Proof.LinkAll
namespace MoulinHelped.Approvals
theorem security : Claims :=
  have W := wired cored
  have J := joined linked MoulinHelped.security.2.2.1
  ⟨fun G k ok => (J G k _ _ _ ok (fun _ _ _ => rfl) small_unit).1 (filed_ends W ok),
    fun G k a ok => (J G k _ _ _ ok (fun _ _ _ => rfl) small_forged).2 (approved_ends W ok) a,
    fun G k ok => (J G k _ _ _ ok (fun _ _ _ => rfl) small_unit).1 (granted_ends W ok),
    fun G k a ok => (J G k _ _ _ ok (fun _ _ _ => rfl) small_cert).2 (certified_ends W ok) a,
    fun G k a ok => (J G k _ _ _ ok (fun _ _ _ => rfl) small_trust).2 (trusted_ends W ok) a⟩
end MoulinHelped.Approvals
