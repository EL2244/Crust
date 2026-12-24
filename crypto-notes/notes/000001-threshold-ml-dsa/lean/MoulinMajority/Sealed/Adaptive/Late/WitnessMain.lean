import MoulinMajority.Sealed.Adaptive.Late.Proof.Counts
import MoulinMajority.Sealed.Adaptive.Late.Proof.Cover
/-! # The checks on the game with falls and late names -/
namespace MoulinMajority.Adaptive.Late
theorem same_when_early : SameWhenEarly := sameWhenEarly
theorem same_game : SameGame := sameGame
theorem covers_falls : CoversFalls := coversFalls
theorem deal_is_exact : DealIsExact := dealIsExact
theorem name_after_fall_counts : NameAfterFallCounts := Counts.counts
theorem committee_first : CommitteeFirst := Counts.committeeFirst
theorem can_be_won : CanBeWon := canBeWon
end MoulinMajority.Adaptive.Late
