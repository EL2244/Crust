import ExactSeeds.Robust.Proof.Reduce
import ExactSeeds.Robust.Proof.Hashes
import ExactSeeds.Robust.Proof.RulesSpent
import ExactSeeds.Robust.Proof.Runs
import ExactSeeds.Robust.Proof.KeysApproved
/-! # The claims on the robust form over the ideal engine -/
namespace ExactSeeds.Robust

theorem reduces : Reduces := Proof.reduces
theorem bounded : Bounded := Proof.bounded
theorem approved : Approved := Proof.approved
theorem one_request : OneRequest := Proof.oneRequest
theorem one_reader : OneReader := Proof.oneReader
theorem spent : Spent := Proof.spent
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem hashes : Hashes := Proof.hashes
theorem keys_reduce : Keys.Reduces := Proof.keysReduces
theorem keys_approved : Keys.Approved := Proof.keysApproved
theorem keys_unforgeable : Keys.Unforgeable := Proof.keysUnforgeable
theorem keys_as_written : Keys.AsWritten := Proof.asWritten
theorem keys_at_design : Keys.AtDesign := Proof.atDesign
theorem signs : Completes.Signs := Proof.signs
theorem stock_loop : Completes.StockLoop := Proof.stockLoop
theorem carried : Completes.Carried := Proof.carried
theorem accepted : Completes.Accepted := Proof.accepted
theorem can_sign : Completes.CanSign := Proof.canSign
theorem audited : Completes.Audited := Proof.audited
theorem audit_sound : Completes.AuditSound := Proof.auditSound
end ExactSeeds.Robust
