import Common.Threshold.Proof.MldsaVotes
import Common.Threshold.Proof.MldsaDiagonal
import Common.Threshold.Proof.GiveUpControls
import Common.Threshold.Proof.Trusting
import Common.Threshold.Proof.Eager
/-! # The goals of a session can be met, and can be lost

All claims are about the list of votes under static corruption, on the synchronous relay, with keys from an honest set-up.
The goals count a session only if each honest signer had approved before its first tick (`Statement/Votes` lists the
limits).

* *With no premise on the signer.* The wire is faithful and delivery ends. If the verifier draws nothing, the honest
  coordinator explains each abort.
* *With a signer that always signs*, no adversary stalls a session or frames a party. ML-DSA-65 is no such signer.
* *With a signer that may give up*, an adversary that asks for `q` signatures among `N` machines does so with chance at
  most `N ε + q δ`, where `ε` is the share of bad keys and `δ` the chance to fail under a good key. ML-DSA-65 meets this
  premise in the random oracle model with `ε = 2^-204` and `δ = 0.98^L`, which is about `2^-23.7` at 814 passes and below
  `2^-380` at 13,107, where the standard's counter for nonces ends. With `ε = 0` the premise forces `δ ≥ 0.63` at 814.
* *Progress.* Two printed networks reach a signature except with chance `#signers · δ`, for the `δ` of a fresh key.
* *Unforgeability.* The goals above do not show that anyone signed. The same scheme meets level 1 from EUF-CMA of one key,
  and loses level 2.
* *Controls.* A coordinator that hangs, one that blames a scapegoat and one that keeps votes without the check all lose.
  The honest coordinator is stalled, and frames its signer, as often as that signer fails. -/
namespace Common.Threshold.Witness
theorem votes_wire_is_faithful : VotesWire := votes_wire
theorem votes_explain_aborts : VotesExplain := votes_explain
theorem votes_meet_session_goals : VotesMeet := votes_meet
theorem votes_meet_session_goals_except : VotesMeetExcept := votes_meet_except
theorem votes_meet_session_goals_random : VotesMeetRandom := votes_meet_random
theorem votes_sign : VotesReach := votes_reach
theorem votes_sign_random : VotesReachRandom := votes_reach_random
theorem votes_meet_level_one : VotesUnforgeable := votes_unforgeable
theorem votes_reduction_cost : VotesToEufCost := votes_to_euf_cost
theorem votes_lose_level_two : VotesFailLevelTwo := votes_fail_level_two
theorem eager_coordinator_meets_goals : EagerMeets := eager_meets
theorem hanging_coordinator_loses : HangingLoses := hanging_loses
theorem scapegoat_coordinator_loses : ScapegoatLoses := scapegoat_loses
theorem trusting_coordinator_loses : TrustingLoses := trusting_loses
theorem trusting_coordinator_is_not_stalled : TrustingNotStalled := fun _ _ _ _ _ _ C hS A => trusting_not_stalled hS C A
theorem signer_that_gives_up_stalls : GivingUpLoses := giving_up_loses
theorem signer_with_no_draw_has_no_middle : NoDrawNoMiddle := no_draw_no_middle
theorem session_premises_met : PremisesMet := premises_met
theorem toy_signer_meets_premises : MoodyMeets := moody_meets votes_meet_except
theorem mldsa_verifier_draws_nothing : MldsaVerifier := mldsa_verifier
theorem mldsa_votes_sign : MldsaVotesReach := mldsa_votes_reach
theorem mldsa_signs_under_usual_keys : MldsaSignsUnderUsual := mldsa_signs_under_usual
theorem mldsa_votes_meet_goals : MldsaVotesMeet := mldsa_votes_meet
theorem mldsa_fails_under_some_key : MldsaNotEveryKey := mldsa_not_every_key
theorem mldsa_votes_numbers : MldsaNumbers := mldsa_numbers
end Common.Threshold.Witness
