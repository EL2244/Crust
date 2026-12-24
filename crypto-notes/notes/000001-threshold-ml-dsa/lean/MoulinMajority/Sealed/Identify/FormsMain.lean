import MoulinMajority.Sealed.Identify.ValuesMain
import MoulinMajority.Sealed.Identify.TightMain
import MoulinMajority.Sealed.Identify.EndsMain
import MoulinMajority.Sealed.Identify.Proof.Forms
import MoulinMajority.Sealed.Identify.Witness.MetAlone
/-! # The theorems on the two forms of cheaters -/
namespace MoulinMajority.Sealed.Identify
theorem one_program_joins : Joins := One.joins
theorem one_program_covers : Covers := One.covers
theorem late_with_cause_alone : LateWithCauseAlone := One.lateAlone late_with_cause
theorem timely_sets_bounded_alone : TimelySetsBoundedAlone := One.timelyAlone timely_sets_bounded
theorem true_findings_classical_alone : TrueFindingsClassicalAlone := One.namesClassical true_findings_classical
theorem failed_sets_classical_alone : FailedSetsClassicalAlone := One.lastsClassical failed_sets_classical
theorem sound_classical_alone : SoundClassicalAlone := One.soundClassical sound_classical
theorem log_changes_nothing_alone : SameAlone := One.sameAlone
theorem ends_true_alone : EndsTrueAlone := One.endsAlone ends_true
theorem premises_met_alone : MetAlone := One.metAlone
theorem probe_capped : ProbeCapped := One.probeCapped
end MoulinMajority.Sealed.Identify
