import MoulinMajority.Sealed.Identify.Proof.SeekTop
import MoulinMajority.Sealed.Identify.Proof.SeekCert
import MoulinMajority.Sealed.Identify.Proof.SeekWorld
import MoulinMajority.Sealed.Identify.Proof.SeekWorldGuard
import MoulinMajority.Sealed.Identify.Proof.SeekTurn
import MoulinMajority.Sealed.Identify.Proof.SureTop
import MoulinMajority.Sealed.Identify.Proof.Lined
import MoulinMajority.Sealed.Identify.Proof.Carry
/-! # The theorems on identification with a search for false sums -/
namespace MoulinMajority.Sealed.Identify
theorem Seek.steps : Seek.Steps := ⟨Seek.drops, Seek.certified, Seek.enters, Seek.tamed, Seek.guards, Seek.turns,
  fun _ _ _ dec B n z hG => Seek.short_traced hG dec B n z, fun _ _ _ dec B n z => Seek.tally_traced dec B n z⟩
theorem no_honest_party_blamed_tight : NoHonestBlamedTight := Seek.names_tight Seek.steps Sure.sure linedBelow carries
theorem failed_sets_bounded_tight : FailedSetsBoundedTight := Seek.lasts_tight Seek.steps Sure.sure linedBelow carries
theorem sound_without_budget_tight : SoundWithoutBudgetTight := Seek.sound_tight Seek.steps Sure.sureApart
theorem true_findings_classical : TrueFindingsClassical := Seek.classical_tight Seek.steps Sure.sure linedBelow carries
theorem failed_sets_classical : FailedSetsClassical := Seek.classical_lasts Seek.steps Sure.sure linedBelow carries
theorem sound_classical : SoundClassical := Seek.sound_classical Seek.steps Sure.sureApart
theorem drops_log : DropsLog := Seek.dropsLog Seek.steps
theorem whole_figures : WholeFigures := Seek.whole_figures
theorem figures : Figures := Seek.figures
end MoulinMajority.Sealed.Identify
