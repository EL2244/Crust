import Refine.GlazeJoined.Proof.Prove.Score
import Refine.GlazeJoined.Proof.Prove.KeyProof
/-! # The prover of a score -/
namespace Refine.GlazeJoined

theorem commits : Commits := Prover.commits
theorem proves : Proves := Prover.proves
theorem lengths : Lengths := Prover.lengths

end Refine.GlazeJoined
