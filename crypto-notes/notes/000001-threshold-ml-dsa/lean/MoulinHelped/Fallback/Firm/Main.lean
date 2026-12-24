import MoulinHelped.Fallback.Firm.Proof.Blame
import MoulinHelped.Fallback.Firm.Proof.True
/-! # The theorems on the fallback under a firm limit -/
namespace MoulinHelped.Fallback.Firm.Main
theorem attempts_bounded : AttemptsBounded := attemptsBounded
theorem no_honest_party_blamed : NoHonestBlamed := noHonestBlamed
theorem failed_sets_bounded : FailedSetsBounded := failedSetsBounded
theorem verdicts_true : VerdictsTrue := verdictsTrue
theorem six_rounds_true : SixRoundsTrue := sixRoundsTrue
theorem reach_passes : ReachPasses := reachPasses
end MoulinHelped.Fallback.Firm.Main
