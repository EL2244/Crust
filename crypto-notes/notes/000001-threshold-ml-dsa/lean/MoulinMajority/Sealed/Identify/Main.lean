import MoulinMajority.Sealed.Identify.Proof.Top
import MoulinMajority.Sealed.Identify.Proof.CountOpened
import MoulinMajority.Sealed.Identify.Proof.SureTop
import MoulinMajority.Sealed.Identify.Proof.Lined
import MoulinMajority.Sealed.Identify.Proof.Carry
import MoulinMajority.Sealed.Identify.Proof.FindTop
import MoulinMajority.Sealed.Identify.Proof.FindBind
import MoulinMajority.Sealed.Identify.Proof.FindRowTop
import MoulinMajority.Sealed.Identify.Proof.FindBlind
import MoulinMajority.Sealed.Identify.Proof.FindHit
import MoulinMajority.Sealed.Identify.Proof.FindHitTrace
/-! # The theorems on identification under the sealed layer -/
namespace MoulinMajority.Sealed.Identify
theorem no_honest_party_blamed : NoHonestBlamed := names_of (clashes Sure.sure) linedBelow carries
theorem failed_sets_bounded : FailedSetsBounded := lasts_of (clashes Sure.sure) linedBelow carries
theorem sound_without_budget : SoundWithoutBudget := sound_of Sure.sureApart
theorem failure_gives_finding : FailureGivesFinding := finds_of Split.splits Binding.binds Row.rows Blind.blinds (Hit.hits_of MoulinMajority.Sealed.Identify.Hit.traces)
theorem failure_gives_finding_classical : FailureGivesFindingClassical := classical_finds failure_gives_finding
theorem counted : Counted := counted_holds
theorem counted_opened : CountedOpened := counted_opened_holds
theorem gains_grow : GainsGrow := gainsGrow
end MoulinMajority.Sealed.Identify
