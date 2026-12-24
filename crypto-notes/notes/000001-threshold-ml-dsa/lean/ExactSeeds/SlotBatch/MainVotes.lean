import ExactSeeds.SlotBatch.Main
import ExactSeeds.SlotBatch.Proof.Joined.VotesOpen
import ExactSeeds.SlotBatch.Witness.JoinApprovers
/-! # The claims on approvals, on 17 approvers and on stock keys -/
namespace ExactSeeds.SlotBatch

theorem wholeVotes : Joined.WholeVotes := Joined.Proof.wholeVotes
theorem votesUnforgeable : Joined.VotesUnforgeable := Joined.Proof.votesUnforgeable_of wholeUnforgeable
theorem votesOpen : Joined.VotesOpen := Joined.Proof.votesOpen
theorem approvingMet : Joined.ApprovingMet := Witness.Join.Approvers.approvingMet
theorem signsStock : Joined.SignsStock := Witness.Join.Approvers.signsStock
end ExactSeeds.SlotBatch
