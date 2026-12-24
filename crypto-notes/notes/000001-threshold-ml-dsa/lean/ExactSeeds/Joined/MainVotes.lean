import ExactSeeds.Joined.Main
import ExactSeeds.Joined.Proof.VotesOpen
import ExactSeeds.Joined.Witness.OnWritten
/-! # The claims on approvals, on written circuits and on stock keys -/
namespace ExactSeeds.Joined

theorem whole_votes : WholeVotes := Proof.wholeVotes
theorem votes_unforgeable : VotesUnforgeable := Proof.votesUnforgeable_of whole_unforgeable
theorem votes_open : VotesOpen := Proof.votesOpen
theorem written_met : WrittenMet := Witness.Written.writtenMet
theorem signs_stock : SignsStock := Witness.Written.signsStock
end ExactSeeds.Joined
