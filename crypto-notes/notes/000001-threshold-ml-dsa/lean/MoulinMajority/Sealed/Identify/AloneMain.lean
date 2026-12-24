import MoulinMajority.Sealed.Identify.Main
import MoulinMajority.Sealed.Identify.TightMain
import MoulinMajority.Sealed.Identify.Proof.AloneTop
/-! # The theorems on identification with bounds on the cheaters alone -/
namespace MoulinMajority.Sealed.Identify
theorem no_honest_party_blamed_alone : NoHonestBlamedAlone := One.rareAlone no_honest_party_blamed
theorem failed_sets_bounded_alone : FailedSetsBoundedAlone := One.rareAlone failed_sets_bounded
theorem sound_without_budget_alone : SoundWithoutBudgetAlone := One.soundAlone sound_without_budget
theorem failure_gives_finding_alone : FailureGivesFindingAlone := One.findsAlone failure_gives_finding
theorem no_honest_party_blamed_tight_alone : NoHonestBlamedTightAlone := One.rareTightAlone no_honest_party_blamed_tight
theorem failed_sets_bounded_tight_alone : FailedSetsBoundedTightAlone := One.rareTightAlone failed_sets_bounded_tight
theorem sound_without_budget_tight_alone : SoundWithoutBudgetTightAlone := One.soundTightAlone sound_without_budget_tight
theorem figures_alone : FiguresAlone := One.figuresAlone
theorem limits_alone : LimitsAlone := One.limitsAlone
theorem answers_pointwise : AnswersPointwise := One.pointwise
end MoulinMajority.Sealed.Identify
