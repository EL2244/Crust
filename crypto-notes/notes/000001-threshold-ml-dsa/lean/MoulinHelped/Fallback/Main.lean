import MoulinHelped.Fallback.Proof.Blame
import MoulinHelped.Fallback.Proof.Findings
import MoulinHelped.Fallback.Proof.Log
import MoulinHelped.Fallback.Proof.TrueTop
import MoulinHelped.Fallback.Proof.TrueVerdicts
import MoulinHelped.Fallback.Proof.Ledger
import MoulinHelped.Fallback.Proof.Apart
import MoulinHelped.Fallback.Proof.CalmTop
import MoulinHelped.Fallback.Proof.SpentTop
/-! # The theorems on the fallback to six rounds -/
namespace MoulinHelped.Fallback.Main
theorem attempts_bounded : AttemptsBounded := attemptsBounded
theorem no_honest_party_blamed : NoHonestBlamed := noHonestBlamed
theorem failure_gives_finding : FailureGivesFinding := failureGivesFinding
theorem failed_sets_bounded : FailedSetsBounded := failedSetsBounded
theorem six_rounds_true : SixRoundsTrue := Link.sixRoundsTrue
theorem verdicts_true : VerdictsTrue := Link.verdictsTrue
theorem short_attempt_counted : Counted := Link.counted
theorem log_tied : LogTied := logTied
theorem counts_verified : CountsVerified := countsVerified
theorem kept_apart : KeptApart := Twice.keptApart
theorem calm_phases_true : CalmPhasesTrue := Calm.calmPhasesTrue
theorem spent_logged : SpentLogged := Spend.spentLogged
theorem opening_counts : OpeningCounts := Spend.openingCounts
end MoulinHelped.Fallback.Main
