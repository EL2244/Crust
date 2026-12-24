import ExactSeeds.SlotSpecified.Proof.Votes
import ExactSeeds.SlotSpecified.Witness.Approvers
/-! # The claims on approvals and on 17 approvers -/
namespace ExactSeeds.SlotBatch.Joined.Specified

theorem votes : Votes := Proof.votes
theorem approvingMet : ApprovingMet := Witness.Approvers.met
end ExactSeeds.SlotBatch.Joined.Specified
