import Common.Threshold.Proof.Rounds.SignedForm
/-! # Lists of ordinary signatures in sessions of several rounds

* *Votes.* With `L` rounds that ask again a signer that gave up, each goal is won with chance at most `N (ε + δ ^ L)`, where
  replies need not be authentic. ML-DSA-65 meets the premises in the random oracle model. A bad key loses whatever `L` is.
* *Charges.* Blame that rests on a signature is sound up to the advantages of a written reduction to EUF-CMA. No constant
  below 1 bounds it, and it fails if statements do not name the session.
* Both main claims also hold in the form `Coordinator.Claims`. -/
namespace Common.Threshold.Rounds.Witness
theorem votes_meet_goals : Votes.Meet := Votes.meet
theorem votes_meet_goals_random : Votes.MeetRandom := Votes.meet_random
theorem votes_in_form : Votes.InForm := Votes.in_form
theorem votes_take_few_rounds : Votes.FewRounds := Votes.few_rounds
theorem votes_are_served : Votes.Serve := Votes.serve
theorem votes_obedient_counts : Votes.ObedientSpends := Votes.obedient_spends
theorem votes_over_mldsa : Votes.Mldsa := Votes.mldsa
theorem votes_lose_under_a_bad_key : Votes.BadKeyLoses := Votes.bad_key_loses
theorem charges_meet_goals : Evidence.Meet := Evidence.meet
theorem charges_in_form : Evidence.InForm := Evidence.in_form
theorem charges_reduction_cost : Evidence.Cost := Evidence.cost
theorem charges_are_acted_on : Evidence.Caught := Evidence.caught
theorem charges_are_served : Evidence.Serve := Evidence.serve
theorem charges_over_mldsa : Evidence.Mldsa := Evidence.mldsa
theorem search_frames : Evidence.SearchFrames := Evidence.search_frames
theorem stale_charge_frames : Evidence.StaleFrames := Evidence.stale_frames
theorem signed_premises_met : Evidence.Premises := Evidence.premises
end Common.Threshold.Rounds.Witness
