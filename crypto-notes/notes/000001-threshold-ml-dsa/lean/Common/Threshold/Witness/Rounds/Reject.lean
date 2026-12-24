import Common.Threshold.Proof.Rounds.RejectForm
/-! # Signers with honest rejection meet the goals of blame, and three controls lose -/
namespace Common.Threshold.Rounds.Reject
theorem excuses_give_blame : ExcusesBlame := excuses_blame
theorem counts_give_blame : CountsBlame := counts_blame
theorem rejection_in_form : InForm := in_form
theorem two_rounds_an_attempt : TwoRoundsEach := two_rounds_each
theorem sessions_sign : Serves := serves
theorem blame_at_first_rejection_frames : FirstRejectionFrames := first_rejection_frames
theorem naming_nobody_loses : NamelessLoses := nameless_loses
theorem excuses_need_binding : LooseExcusesLose := loose_excuses_lose
theorem bounds_in_numbers : Numbers := numbers
theorem premises_can_be_met : PremisesMet := premises_met
end Common.Threshold.Rounds.Reject
