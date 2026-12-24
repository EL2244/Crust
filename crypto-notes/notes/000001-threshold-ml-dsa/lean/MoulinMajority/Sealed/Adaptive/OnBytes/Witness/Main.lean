import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Seals
import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Late
/-! # The witnesses and the controls for the sealed game on bytes with falls: the theorems -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness.Main
theorem fall_shows : FallShows := fallShows
theorem met : Met := Witness.met
theorem can_be_won : CanBeWon := canBeWon
theorem can_be_won_quantum : CanBeWonQuantum := canBeWonQuantum
theorem past_bound : PastBound := pastBound
theorem needs_sum : NeedsSum := needsSum
theorem needs_hashes : NeedsHashes := needsHashes
theorem opens_at_fall : OpensAtFall := opensAtFall
theorem stays_shut : StaysShut := staysShut
theorem needs_each_tag : NeedsEachTag := needsEachTag
theorem signs_across_fall : SignsAcrossFall := signsAcrossFall
theorem late_fall : LateFall := lateFall
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness.Main
