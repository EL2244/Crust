import Common.Threshold.Proof.StepsKeys
import Common.Threshold.Proof.Resume
/-! # The notions are apart, and a resumed run is seen

No two of the levels, the ways of counting, the strong and the one-more form coincide, and each clause of protection
decides some play at three of five. A signer of two rounds with fresh nonces, which drops an open nonce at each
command, loses its key to a snapshot that resumes inside a run, and answers once in each run if restores close the open
runs. A signer whose nonce comes from a stored count loses its key if a restart reads a missing count as 0, and no machine
uses a count twice if restarts find it. The two losses are proved for a fixed table in which the two challenges always differ. -/
namespace Common.Threshold.Witness
theorem levels_are_apart : Steps.Levels := Steps.levels
theorem four_without_three : Steps.FourWithoutThree := Steps.four_without_three
theorem outsider_voids_excuse : Steps.Outsider := Steps.outsider
theorem ways_are_apart : Steps.Ways := Steps.ways_part
theorem strong_form_counts_marks : Steps.Strong := Steps.strong
theorem one_more_counts_signatures : Steps.OneMore := Steps.one_more
theorem other_commands_excuse_nothing : Steps.NoExcuse := Steps.no_excuse
theorem new_committee_must_take : Steps.Taken := Steps.taken
theorem consents_count_by_session : Steps.Consents := Steps.consents
theorem birth_is_read_in_one_run : Steps.Birth := Steps.birth
theorem corrupt_clone_counts : Steps.Clone := Steps.clone
theorem erasure_is_read_by_holding : Steps.Erasure := Steps.erasure
theorem schnorr_loses_to_resumed_run : ResumeBreaks := resume_breaks
theorem default_restore_closes_runs : DefaultClosesRuns := default_closes_runs
theorem schnorr_loses_to_lost_count : LostCountBreaks := lost_count_breaks
theorem closed_runs_get_one_answer : OneAnswer := one_answer
theorem kept_count_never_repeats : CountNeverRepeats := count_never_repeats
end Common.Threshold.Witness
