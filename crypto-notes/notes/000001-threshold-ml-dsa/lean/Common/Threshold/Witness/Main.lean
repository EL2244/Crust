import Common.Threshold.Proof.Control
import Common.Threshold.Proof.Gather
import Common.Threshold.Proof.LateFixed
import Common.Threshold.Proof.Idle
import Common.Threshold.Proof.MldsaUsual
/-! # The game can be met, and it can be lost

A list of signatures under the parties' own keys meets the highest level. Under static corruption of at most `T - 1`
parties of each committee, the chance of a forgery counted at release is at most the sum over the honest parties of the
advantages of forging the underlying signatures. This holds at each fixed oracle and in the random oracle model, for a
one-to-one code of statements and a verifier that draws nothing. The same list reaches a signature on a written-out
network except with chance `#signers · δ`, where `δ` is the chance that one signature on the statement fails under a
fresh key, at each fixed oracle and in the random oracle model. Under a loop bound, ML-DSA's signer gives up after `L` passes, so it never
signs for certain. In the random oracle model one signature of ML-DSA-65 fails with chance at most `0.98^L + 2^-204`, which
is about `2^-23.7` at the standard's least bound of 814 passes. So the list over it signs except with chance below
`#signers · 2^-203` at 13,107 passes, where the standard's counter for nonces ends.

A toy outside the game shows what committees named late can cost. Its parties mask their secrets by a random-oracle
value in `GF(p)^k` at the committee's label. For prime `p`, a label fixed first changes a verdict by at most `p^-k`. An
adversary that queries `q` labels and names the first whose value is zero, or else a new one, reads the secret with chance
exactly `1/p + (1 - 1/p)(1 - (1 - p^-k)^(q+1))`, which passes the fixed label's `1/p + p^-k` from `q = 1` for odd `p`. No
adversary whose first part makes `q` queries does better than `1/p + (q + 1) p^-k`: a loss of a factor `q + 1` on the term
`p^-k`, and not a break.

## What the controls show

A control takes a scheme or a log that should lose, or a definition that should give nothing away, and shows that it
does so.

* *Approval.* The careless list, whose parties sign what the network sends them, loses at each level with chance at least
  `1 - δ`, at each fixed oracle and in the random oracle model, and so over ML-DSA-65.
* *Excuses.* A key survives the corruption of the party that made it. One consent of an old party moves no key above
  level 0. Corrupt parties excuse no message by themselves. Level 3 asks for the parties' own tokens, and is level 4 in
  a scheme with none.
* *Idleness.* A scheme reaches no signature if it never notes one, if it has no given key and never notes one, or if it
  asks a resource whether a machine is corrupt and then stops, with one corrupt from the start. A blame of a corrupt
  machine frames nobody.

The controls of robustness and blame are in `Witness/Abort`, what local blame protects in `Witness/Blame`, and the
controls of faults and ideal resources in `Witness/Faults`.

## What the game does not catch

These cases rest on the rules in the header of `Threshold` and on what a claim prints. Nothing is proved about them here.

* A scheme that never notes an erasure meets under mobile corruption whatever it meets under adaptive corruption.
* A resource of the claim's own may serve only honest callers, name the corrupt machines, or deliver without the network.
* Tokens that are noted only at the answer make level 3 read as level 2, and so do tokens that are never noted when
  counting is at approval.
* A committee may list `T - 1` cards that no machine carries, and one corruption then ends the claim for its key.
* A nonce may come from the run number if the claim is not made under restores. -/
namespace Common.Threshold.Witness
theorem list_meets_highest_level : ListUnforgeable := list_unforgeable
theorem list_meets_highest_level_random : ListUnforgeableRandom := list_unforgeable_random
theorem list_signs : ListReaches := list_reaches
theorem list_signs_random : ListReachesRandom := list_reaches_random
theorem fixed_label_hides : Late.Hides := Late.hides
theorem fixed_label_is_safe : Late.FixedSafe := Late.fixed_safe
theorem fixed_label_is_safe_once : Late.FixedSafeOnce := Late.fixed_safe_once
theorem late_label_reads : Late.LateReads := Late.late_reads
theorem late_label_gains_little : Late.LateBounded := Late.late_bounded
theorem late_label_beats_fixed : Late.LateBeatsFixed := Late.late_beats_fixed
theorem careless_list_loses : CarelessLoses := careless_loses
theorem careless_list_loses_random : CarelessLosesRandom := careless_loses_random
theorem mldsa_fails_seldom : MldsaSignsExcept := mldsa_signs_except
theorem mldsa_never_signs_surely : MldsaNeverSigns := mldsa_never_signs_all
theorem mldsa_list_signs : MldsaListReaches := mldsa_list_reaches
theorem mldsa_careless_list_loses : MldsaCarelessLoses := mldsa_careless_loses
theorem key_survives_its_maker : KeyStays := key_stays
theorem one_consent_moves_no_key : OneConsentMovesNothing := one_consent_moves_nothing
theorem corrupt_parties_excuse_nothing : CorruptExcuseNothing := corrupt_excuse_nothing
theorem level_three_asks_for_tokens : LevelThreeReadsTokens := level_three_reads_tokens
theorem idle_schemes_reach_nothing : IdleReachesNothing := Idle.idle_reaches_nothing
theorem blame_of_corrupt_frames_nobody : BlameOfCorruptIsFair := Idle.blame_of_corrupt_is_fair
end Common.Threshold.Witness
