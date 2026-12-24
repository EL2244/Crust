import MoulinMajority.WithoutKeyFile.Proof.Approvals.All
import MoulinMajority.WithoutKeyFile.Proof.Combined.All
/-! # The claims on approvals where a stored share signs and deals with or without a key file -/
namespace MoulinMajority.WithoutKeyFile
theorem approvals : Approvals.Claims := Approvals.security
theorem combined : OnBytes.Claims := OnBytes.claims
end MoulinMajority.WithoutKeyFile
