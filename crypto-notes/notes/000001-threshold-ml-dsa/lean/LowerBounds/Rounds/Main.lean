import LowerBounds.Rounds.Proof.Distinct
import LowerBounds.Rounds.Proof.BalanceSets
import LowerBounds.Rounds.Proof.Fresh
import LowerBounds.Rounds.Proof.SameHop
import LowerBounds.Rounds.Proof.Covering
import LowerBounds.Rounds.Proof.Voters
import LowerBounds.Rounds.Proof.WholeNetwork
import LowerBounds.Rounds.Proof.Guess
import LowerBounds.Rounds.Proof.Digest
import LowerBounds.Rounds.Proof.OwnCalls
import LowerBounds.Rounds.Proof.Answers
import LowerBounds.Rounds.Proof.Follows
import LowerBounds.Rounds.Proof.Entry
import LowerBounds.Rounds.Proof.Prepared
import LowerBounds.Rounds.Proof.SameHopCounts
import LowerBounds.Rounds.Proof.Sums
import LowerBounds.Rounds.Proof.Salt
/-! # Lower bounds on rounds and delays: the theorems

The statements come in three layers, and read best in this order.

1. *Rows.* `Search` has the format, the omitted query and the birthday search. `Network` and `Distinct` have delays, and `Voters`,
   `SameHop`, `SameHopLast`, `Covering` and `SameHopErrors` have votes. `Answers`, `Follows`, `Entry` and `Prepared`
   hold the remarks, `Salt` has requests with a free part, and `Sums` has sums of open sessions. `Guess` turns a level into a small omitted-query error.
2. *The whole oracle.* `Fresh` repeats `Search`, and `WholeNetwork` repeats `Network`, with no row kept apart.
3. *The standard.* `Verifier`, `Balance`, `BalanceGood`, `BalanceSets` and `Digest` tie the format to FIPS 204. `OneOracle` joins all,
   on the standard's verifier with SHAKE256 as one random oracle, and `OwnCalls` counts the coalition's own calls there.

Numbered theorems and tables in the comments are those of `proofs/lower-bounds/rounds.md`. -/
namespace LowerBounds.Rounds

theorem has_point : HasPoint := has_point_proof
theorem transfer : Transfer := transfer_proof
theorem has_format : HasFormat := has_format_proof
theorem has_finite_format : HasFiniteFormat := has_finite_format_proof
theorem balance : Balance := balance_proof
theorem runs_out : RunsOut := runs_out_proof
theorem ball_ties : BallTies := ball_ties_proof
theorem lands_ties : LandsTies := lands_ties_proof
theorem good_tables : GoodTables := good_tables_proof
theorem good_ties : GoodTies := good_ties_proof
theorem omitted_query : OmittedQuery := omitted_query_proof
theorem guess_sum : GuessSum := guess_sum_proof
theorem omitted_level : OmittedLevel := omitted_level_proof
theorem guess90 : Guess90 := guess90_proof
theorem birthday_search : Birthday := birthday_proof
theorem cost : Cost := cost_proof
theorem sizes : Sizes := sizes_proof
theorem levels : Levels := levels_proof
theorem fresh_omitted : FreshOmitted := fresh_omitted_proof
theorem fresh_birthday : FreshBirthday := fresh_birthday_proof
theorem fresh_level65 : FreshLevel65 := fresh_level65_proof
theorem fresh_digests : FreshDigests := fresh_digests_proof
theorem digest_of : DigestOf := digest_of_proof
theorem key_only : KeyOnly := key_only_proof
theorem light_cone : LightCone := light_cone_proof
theorem triangle : Triangle := triangle_proof
theorem someone_hashes : SomeoneHashes := someone_hashes_proof
theorem listing : Listing := listing_proof
theorem delays65 : Delays65 := delays65_proof
theorem one_corrupt65 : OneCorrupt65 := one_corrupt65_proof
theorem few_corrupt65 : FewCorrupt65 := few_corrupt65_proof
theorem fresh_someone_hashes : FreshSomeoneHashes := fresh_someone_hashes_proof
theorem fresh_listing : FreshListing := fresh_listing_proof
theorem fresh_delays65 : FreshDelays65 := fresh_delays65_proof
theorem fresh_one_corrupt65 : FreshOneCorrupt65 := fresh_one_corrupt65_proof
theorem fresh_few_corrupt65 : FreshFewCorrupt65 := fresh_few_corrupt65_proof
theorem one_oracle65 : OneOracle65 := one_oracle65_proof
theorem voters : Voters := voters_proof
theorem one_escapes : OneEscapes := one_escapes_proof
theorem same_hop_last : SameHopLast := same_hop_last_proof
theorem every_silent : EverySilent := every_silent_proof
theorem schonheim_bound : Schonheim := schonheim_proof
theorem every_silent_sharp : EverySilentSharp := every_silent_sharp_proof
theorem last_numbers : LastNumbers := last_numbers_proof
theorem same_hop : SameHop := same_hop_proof
theorem every_split : EverySplit := every_split_proof
theorem hop_numbers : HopNumbers := hop_numbers_proof
theorem omitted_answer : OmittedAnswer := omitted_answer_proof
theorem answer_queries : AnswerQueries := answer_queries_proof
theorem someone_answers : SomeoneAnswers := someone_answers_proof
theorem hashes_early : HashesEarly := hashes_early_proof
theorem follows65 : Follows65 := follows65_proof
theorem entry_walks : EntryWalks := entry_walks_proof
theorem entry_delays65 : EntryDelays65 := entry_delays65_proof
theorem entry65 : Entry65 := entry65_proof
theorem many_prepared : ManyPrepared := many_prepared_proof
theorem silent_owner : SilentOwner := silent_owner_proof
theorem silence_mean : SilenceMean := silence_mean_proof
theorem every_silent_chance : EverySilentChance := every_silent_chance_proof
theorem every_split_sharp : EverySplitSharp := every_split_sharp_proof
theorem every_split_chance : EverySplitChance := every_split_chance_proof
theorem free_salt : FreeSalt := free_salt_proof
theorem free_salt65 : FreeSalt65 := free_salt65_proof
theorem sum_parity : SumParity := sum_parity_proof
theorem sum_point : SumPoint := sum_point_proof
theorem sum_verifies : SumVerifies := sum_verifies_proof
theorem sum_sizes : SumSizes := sum_sizes_proof
theorem named_signer65 : NamedSigner65 := named_signer65_proof
theorem some_signer65 : SomeSigner65 := some_signer65_proof
theorem seventeen65 : Seventeen65 := seventeen65_proof
theorem balance_sets : Sets.Balance := Sets.balance_proof
theorem runs_out_sets : Sets.RunsOut := Sets.runs_out_proof
theorem ties_sets : Sets.Ties := Sets.ties_proof
theorem good_at_cap : GoodAtCap := good_at_cap_proof
theorem named_points65 : NamedPoints65 := named_points65_proof
theorem few_points65 : FewPoints65 := few_points65_proof
theorem share_figures : ShareFigures := share_figures_proof
theorem lands_sets : Sets.Lands := Sets.lands_proof

end LowerBounds.Rounds
